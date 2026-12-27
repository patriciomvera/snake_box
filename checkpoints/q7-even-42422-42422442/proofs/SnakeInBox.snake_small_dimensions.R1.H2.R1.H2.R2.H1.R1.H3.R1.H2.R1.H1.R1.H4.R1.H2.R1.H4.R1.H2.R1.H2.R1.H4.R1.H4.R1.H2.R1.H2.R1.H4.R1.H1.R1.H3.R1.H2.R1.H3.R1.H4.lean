import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s32566 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391797) (lf 57349) (lf 57349)) (node (lf 22542605918217) (lf 105564391079976) (lf 22542605918217) (lf 22542605918217)) (node (lf 1613893) (lf 828747552714588168) (lf 1613893) (lf 1613893)) (node (lf 16175145129) (lf 9076734907762302648328) (lf 16175145129) (lf 16175145129))) (node (node (lf 900812293645844612) (lf 3219847) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7449468967) (lf 139651399532616) (lf 7449468967) (lf 7449468967)) (node (lf 121509793800333) (lf 1098963530759962638) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114718383) (lf 6125057705276382412822) (lf 17114718383) (lf 17114718383))) (node (node (lf 810733704834072708) (lf 864780749256523806) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 134702322458773) (lf 7527055300772736909352) (lf 134702322458773) (lf 134702322458773)) (node (lf 104576584825608356753915930) (lf 1071946881670430756) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204310421687) (lf 9002947964452679057476) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 12819095695) (lf 105558753960000) (lf 12819095695) (lf 12819095695)) (node (lf 1564851) (lf 9371810776238875213870) (lf 1564851) (lf 1564851)) (node (lf 1892581) (lf 1062977065811017832) (lf 1892581) (lf 1892581)) (lf 17249050865))) (node (node (node (lf 729663413244969092) (lf 3195205) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 7046766601) (lf 117659287601196) (lf 7046766601) (lf 7046766601)) (node (lf 1646727) (lf 140747891343368) (lf 1646727) (lf 1646727)) (node (lf 68726792478797) (lf 6789077436038792790028) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9887652997285959254020) (lf 10940039198) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3154485289) (lf 131956428636256) (lf 3154485289) (lf 3154485289)) (node (lf 1071978771065159822) (lf 1130511268542185492) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 132507192074449) (lf 1153049058022850582) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 118209782145171) (lf 1008898686447255592) (lf 118209782145171) (lf 118209782145171)) (node (lf 93696104703966975552176150) (lf 7896107275837910876200) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1810525) (lf 1071947981182058534) (lf 1810525) (lf 1810525)) (node (lf 140753999134952) (lf 1153055658985029712) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 417827) (lf 138549404860500) (lf 417827) (lf 417827)) (node (lf 4094074909) (lf 8855337974269622157364) (lf 4094074909) (lf 4094074909)) (node (lf 7852630117) (lf 1130538762373087342) (lf 7852630117) (lf 7852630117)) (lf 3293443))) (node (node (node (lf 10000375941) (lf 3490145) (lf 10000375941) (lf 10000375941)) (node (lf 1044936279962468488) (lf 105565196386356) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7047028745) (lf 936833944040112140) (lf 7047028745) (lf 7047028745)) (node (lf 132507057823917) (lf 1153012773601722382) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1171471) (lf 13691543628) (lf 1171471) (lf 1171471)) (node (lf 3691421747) (lf 7379508363183486566428) (lf 3691421747) (lf 3691421747)) (node (lf 132506252353741) (lf 747682760361295894) (lf 132506252353741) (lf 132506252353741)) (node (lf 16309182643) (lf 1153029267752779812) (lf 16309182643) (lf 16309182643))) (node (node (lf 172041) (lf 810743601377476654) (lf 172041) (lf 172041)) (node (lf 9076653868811560468630) (lf 7527055302971760164908) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 1071957876786708536) (lf 1826911) (lf 1826911)) (lf 14020088513050675347548)) (node (node (lf 125905424130181) (lf 92369446043676) (lf 125905424130181) (lf 125905424130181)) (node (lf 4362592311) (lf 8855337980866691924032) (lf 4362592311) (lf 4362592311)) (node (lf 9003074085041038983332) (lf 6789068426640514777096) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3326223))) (node (node (node (lf 11208302727) (lf 3342701) (lf 11208302727) (lf 11208302727)) (node (lf 3020201997) (lf 138550679928886) (lf 3020201997) (lf 3020201997)) (node (lf 1925323) (lf 738675560569667598) (lf 1925323) (lf 1925323)) (node (lf 69826572574767) (lf 7674674278363839266836) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5570224147) (lf 810737553593761820) (lf 5570224147) (lf 5570224147)) (node (lf 93089501971846011145191444) (lf 8855337962174994251806) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16577716439) (lf 1107970730551590934) (lf 16577716439) (lf 16577716439)) (node (lf 1135041812513980596) (lf 1153051258119880742) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10537312397) (lf 963869287243235380) (lf 10537312397) (lf 10537312397)) (node (lf 12953526455) (lf 9298059827641410191404) (lf 12953526455) (lf 12953526455)) (node (lf 1843297) (lf 1098986071620747332) (lf 1843297) (lf 1843297)) (lf 141304358953199)) (node (node (lf 88859811120682653817520134) (lf 95668115193886) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 17114325175) (lf 1135039055815114836) (lf 17114325175) (lf 17114325175)) (node (lf 16577781927) (lf 1153011673687425032) (lf 16577781927) (lf 16577781927)) (lf 3260709)))) (node (node (node (node (lf 548871) (lf 3424567) (lf 548871) (lf 548871)) (node (lf 7046766631) (lf 117659019165736) (lf 7046766631) (lf 7046766631)) (node (lf 97926681079912863791333380) (lf 936833943771676680) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925227) (lf 9003074032256896827400) (lf 1925227) (lf 1925227))) (node (node (lf 1138699) (lf 3441021) (lf 1138699) (lf 1138699)) (node (lf 61026049777679) (lf 131955086458956) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707800064226900869260) (lf 140747891392526) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584211053) (lf 9076536757075279380502) (lf 7584211053) (lf 7584211053))) (node (node (lf 810733704834072708) (lf 1008895937332641822) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9002839869819446395028) (lf 9371729708147047514152) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056413) (lf 140748495478820) (lf 2056413) (lf 2056413)) (node (lf 140204310192311) (lf 1153049061109858372) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 15101075615) (lf 1135012670153392192) (lf 15101075615) (lf 15101075615)) (node (lf 1466539) (lf 9371846805035894243374) (lf 1466539) (lf 1466539)) (node (lf 1925351) (lf 1130537662458789992) (lf 1925351) (lf 1925351)) (lf 141304224686273))) (node (node (node (lf 2483101701) (lf 3342661) (lf 2483101701) (lf 2483101701)) (node (lf 128104447402149) (lf 139649520484396) (lf 128104447402149) (lf 128104447402149)) (node (lf 1892487) (lf 666609718919331852) (lf 1892487) (lf 1892487)) (node (lf 62129722466349) (lf 7674584201973245181964) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112710479093899) (lf 11544059948) (lf 112710479093899) (lf 112710479093899)) (node (lf 7583686697) (lf 139654083887216) (lf 7583686697) (lf 7583686697)) (node (lf 62128917192781) (lf 1130531059751780372) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419347153) (lf 1153055655092715542) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 118209782145159) (lf 1144006675268616232) (lf 118209782145159) (lf 118209782145159)) (node (lf 101717107859607) (lf 9371846801737359360040) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241820749) (lf 1107976778201088038) (lf 6241820749) (lf 6241820749)) (node (lf 140753999036600) (lf 9076897092324469669996) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 1466531) (lf 1080981569252753494) (lf 1466531) (lf 1466531)) (node (lf 8389107741) (lf 8855401024664405458996) (lf 8389107741) (lf 8389107741)) (node (lf 7852564517) (lf 140754334679156) (lf 7852564517) (lf 7852564517)) (lf 3547567))) (node (node (node (lf 13221666949) (lf 3195235) (lf 13221666949) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 117659824472116) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15638077641) (lf 1062934733606715404) (lf 15638077641) (lf 15638077641)) (node (lf 139104127590605) (lf 6124994653782087483412) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1215997189164187654) (lf 14362001475) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 16308936883) (lf 7379454321087469649950) (lf 16308936883) (lf 16308936883)) (node (lf 14430134419) (lf 882790749182656534) (lf 14430134419) (lf 14430134419)) (node (lf 68727329300533) (lf 9002947946860493013028) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1269787) (lf 900815587817930787) (lf 1269787) (lf 1269787)) (node (lf 3825655861) (lf 7527082324569524437036) (lf 3825655861) (lf 3825655861)) (node (lf 6376054815) (lf 1107986673805738040) (lf 6376054815) (lf 6376054815)) (lf 114852565098911132447113276)) (node (node (lf 125906229436549) (lf 100066027552796) (lf 125906229436549) (lf 125906229436549)) (node (lf 4228309039) (lf 8855401031261475225664) (lf 4228309039) (lf 4228309039)) (node (lf 7047274535) (lf 1153002877594271752) (lf 7047274535) (lf 7047274535)) (lf 3440925))) (node (node (node (lf 1171591) (lf 3342703) (lf 1171591) (lf 1171591)) (node (lf 130303739125925) (lf 12885590080) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162629) (lf 828747553117241358) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507192090799) (lf 9002839851673342902292) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12013723795) (lf 89620667334684) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740197) (lf 9298239963929923944478) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510272597) (lf 747687708499165220) (lf 6510272597) (lf 6510272597)) (node (lf 69826975031351) (lf 9002893914660080746552) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 121506572181645) (lf 864791194952532022) (lf 121506572181645) (lf 121506572181645)) (node (lf 12416622761) (lf 1080958476085788716) (lf 12416622761) (lf 12416622761)) (node (lf 15101305041) (lf 140750642962500) (lf 15101305041) (lf 15101305041)) (lf 9445881521099197104318)) (node (node (lf 127005338443943) (lf 109961766567966) (lf 127005338443943) (lf 127005338443943)) (node (lf 1581121) (lf 698134917183275016) (lf 1581121) (lf 1581121)) (node (lf 13282160193960349040712) (lf 1153012773199069192) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3211559)))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 1204357) (lf 1204357)) (node (lf 3825541157) (lf 139649252048936) (lf 3825541157) (lf 3825541157)) (node (lf 112713432342661) (lf 1062934733338279944) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906726091) (lf 1153055654153191432) (lf 15906726091) (lf 15906726091))) (node (node (lf 9597722763) (lf 3383707) (lf 9597722763) (lf 9597722763)) (node (lf 131404458746023) (lf 15033172052) (lf 131404458746023) (lf 131404458746023)) (node (lf 1712331) (lf 738675560972320788) (lf 1712331) (lf 1712331)) (node (lf 62129722695761) (lf 1153012774138593302) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3691241495) (lf 783718705078321192) (lf 3691241495) (lf 3691241495)) (node (lf 31339772698647) (lf 8855247895680004816936) (lf 31339772698647) (lf 31339772698647)) (node (lf 2056415) (lf 882796796832153638) (lf 2056415) (lf 2056415)) (node (lf 16577896633) (lf 1153055658179723332) (lf 16577896633) (lf 16577896633))) (node (node (lf 123158188507292) (lf 1080973872671359048) (lf 123158188507292) (lf 123158188507292)) (node (lf 2056363) (lf 1080959575597416494) (lf 2056363) (lf 2056363)) (node (lf 1925283) (lf 1130534364192292972) (lf 1925283) (lf 1925283)) (lf 17248821441))) (node (node (node (lf 4630618117) (lf 3293521) (lf 4630618117) (lf 4630618117)) (node (lf 101716168319113) (lf 109962840309806) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874309) (lf 738675560435449868) (lf 57729796874309) (lf 57729796874309)) (node (lf 139104396091627) (lf 1153022669072302092) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 112711552835717) (lf 12215148598) (lf 112711552835717) (lf 112711552835717)) (node (lf 7583834157) (lf 6420241642551826022428) (lf 7583834157) (lf 7583834157)) (node (lf 14027432137) (lf 1130534358286712852) (lf 14027432137) (lf 14027432137)) (node (lf 1153054011731804368) (lf 9076545771971115532324) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 963870385950048390) (lf 864785697394393132) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135801968418967) (lf 1080956277062533160) (lf 135801968418967) (lf 135801968418967)) (node (lf 6241755165) (lf 882806692436803640) (lf 6241755165) (lf 6241755165)) (lf 1040507)) (node (node (lf 88255274378863047984037892) (lf 1144031961552699459) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16980123837) (lf 9371810780636921724982) (lf 16980123837) (lf 16980123837)) (node (lf 15638241477) (lf 5534653800828964536328) (lf 15638241477) (lf 15638241477)) (lf 3293449))) (node (node (node (lf 1006706695) (lf 3211625) (lf 1006706695) (lf 1006706695)) (node (lf 11745452171) (lf 139650057355316) (lf 11745452171) (lf 11745452171)) (node (lf 114912455598217) (lf 1098963530625744908) (lf 114912455598217) (lf 114912455598217)) (node (lf 9298240007368016167116) (lf 1153003977911222292) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 11745222795) (lf 16912769148) (lf 11745222795) (lf 11745222795)) (node (lf 8929043885775664726162) (lf 8855211861385427648542) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7852433477) (lf 1044920335768289302) (lf 7852433477) (lf 7852433477)) (node (lf 13724904574675183108148) (lf 9076861023945032040484) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1302683) (lf 95668451049518) (lf 1302683) (lf 1302683)) (node (lf 35737953542185) (lf 7527091331768779194412) (lf 35737953542185) (lf 35737953542185)) (node (lf 17114603743) (lf 936856485035114564) (lf 17114603743) (lf 17114603743)) (lf 9445872513900345131196)) (node (node (lf 8412526037914533249156) (lf 10469670940) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8523341871) (lf 1080973869248577608) (lf 8523341871) (lf 8523341871)) (node (lf 16040927463) (lf 8559964864919107715080) (lf 16040927463) (lf 16040927463)) (lf 3359007))) (node (node (node (lf 1122313) (lf 3277173) (lf 1122313) (lf 1122313)) (node (lf 1062952877763674276) (lf 138551351017536) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344827885064449117683724) (lf 936833944174329870) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 140203907735727) (lf 8560226080294565445652) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1220629) (lf 1080953531236483100) (lf 1220629) (lf 1220629)) (node (lf 134702322573477) (lf 7379472340983537303592) (lf 134702322573477) (lf 134702322573477)) (node (lf 712777) (lf 882795697320525860) (lf 712777) (lf 712777)) (node (lf 16577880247) (lf 9076734934150581715000) (lf 16577880247) (lf 16577880247))) (node (node (lf 52228882882575) (lf 100061195821110) (lf 52228882882575) (lf 52228882882575)) (node (lf 516147) (lf 8855247898978539700270) (lf 516147) (lf 516147)) (node (lf 843877) (lf 1062963871671484496) (lf 843877) (lf 843877)) (lf 141304359002337)) (node (node (lf 6715398561535624495238) (lf 123155906297886) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 17248559295) (lf 698139315229851656) (lf 17248559295) (lf 17248559295)) (node (lf 13282160193960348811304) (lf 1153022668803866632) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3326247)))) (node (node (node (node (lf 1335431) (lf 3440961) (lf 1335431) (lf 1335431)) (node (lf 57728185999397) (lf 105564659515436) (lf 57728185999397) (lf 57728185999397)) (node (lf 125357748953220) (lf 1098963530357309448) (lf 125357748953220) (lf 125357748953220)) (node (lf 9224444023324234301610) (lf 6789068428839538032652) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1155085) (lf 3539327) (lf 1155085) (lf 1155085)) (node (lf 1071952929991475342) (lf 123159664394326) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16040730767) (lf 828747553519894548) (lf 16040730767) (lf 16040730767)) (node (lf 132507192107241) (lf 1153022669743390742) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 30238650327047) (lf 864783498371137576) (lf 30238650327047) (lf 30238650327047)) (node (lf 65424633258007) (lf 7379562412976084877352) (lf 65424633258007) (lf 65424633258007)) (node (lf 1728667) (lf 1044926383417786406) (lf 1728667) (lf 1728667)) (node (lf 17248985321) (lf 9076843033735778336848) (lf 17248985321) (lf 17248985321))) (node (node (lf 1335331) (lf 117658683621460) (lf 1335331) (lf 1335331)) (node (lf 4362575917) (lf 7379562419573154644020) (lf 4362575917) (lf 4362575917)) (node (lf 7315726437) (lf 140754334613612) (lf 7315726437) (lf 7315726437)) (lf 3187075))) (node (node (node (lf 9463472261) (lf 3539291) (lf 9463472261) (lf 9463472261)) (node (lf 828755251310133384) (lf 131953073193006) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729259970569) (lf 828747552983023628) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127639725) (lf 6789068429939049660430) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 918828891447050372) (lf 13422362659) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1369155862459154472) (lf 6715398554930970476572) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 16174948553) (lf 140747891441684) (lf 16174948553) (lf 16174948553)) (node (lf 16443662547) (lf 8560118002699601379364) (lf 16443662547) (lf 16443662547))) (node (node (lf 3825393673) (lf 1008900885470511148) (lf 3825393673) (lf 3825393673)) (node (lf 9076653869361651925158) (lf 6641611587432091074604) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101304989) (lf 1044936279022436408) (lf 15101304989) (lf 15101304989)) (lf 2056427)) (node (node (lf 95119098552453) (lf 1135039058432458864) (lf 95119098552453) (lf 95119098552453)) (node (lf 12684992669) (lf 9371846809433940754486) (lf 12684992669) (lf 12684992669)) (node (lf 15906676901) (lf 8707493781512778776584) (lf 15906676901) (lf 15906676901)) (lf 3244301))) (node (node (node (lf 2617368583) (lf 3178861) (lf 2617368583) (lf 2617368583)) (node (lf 3020251173) (lf 12214501430) (lf 3020251173) (lf 3020251173)) (node (lf 12175328511995280900106) (lf 140754333827084) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 9298226494919463764140) (lf 9002749779680795328532) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11745353871) (lf 734173611149213724) (lf 11745353871) (lf 11745353871)) (node (lf 64325255864357) (lf 7379508364282998194206) (lf 64325255864357) (lf 64325255864357)) (node (lf 1761367) (lf 1071941933532561430) (lf 1761367) (lf 1761367)) (node (lf 16443662517) (lf 8560118003799113007142) (lf 16443662517) (lf 16443662517))) (node (node (lf 10478020865789331144716) (lf 819754099167117364) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 106115288719541) (lf 8265006130714777223212) (lf 106115288719541) (lf 106115288719541)) (node (lf 14967038111) (lf 1062957274601717828) (lf 14967038111) (lf 14967038111)) (lf 2089087)) (node (node (lf 30239724199943) (lf 138548935098396) (lf 30239724199943) (lf 30239724199943)) (node (lf 12953575583) (lf 9372081006510169096264) (lf 12953575583) (lf 12953575583)) (node (lf 16577847527) (lf 7674584199774221926408) (lf 16577847527) (lf 16577847527)) (lf 3522847))) (node (node (node (lf 110512261111943) (lf 3277175) (lf 110512261111943) (lf 110512261111943)) (node (lf 1062952877763625100) (lf 117661166649416) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130306155323589) (lf 1062934733740933134) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943791) (lf 8707908119275567382548) (lf 16040943791) (lf 16040943791))) (node (node (lf 5704687637) (lf 774708756708950046) (lf 5704687637) (lf 5704687637)) (node (lf 134702591025317) (lf 8855211866882985787432) (lf 134702591025317) (lf 134702591025317)) (node (lf 794697) (lf 1044925283906158628) (lf 794697) (lf 794697)) (node (lf 16577781975) (lf 1153052358839484472) (lf 16577781975) (lf 16577781975))) (node (node (lf 10551960982613777367054) (lf 1135007172595253302) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1548467) (lf 9371765740242601426990) (lf 1548467) (lf 1548467)) (node (lf 942183) (lf 1098992668690514000) (lf 942183) (lf 942183)) (lf 17249067201)) (node (node (lf 8486322024707295297670) (lf 94569274638376) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1153027620231151800) (lf 738675560167014408) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16175145189) (lf 9076680864566774104072) (lf 16175145189) (lf 16175145189)) (lf 3178801))))) (node (node (node (node (node (lf 90117) (lf 3424565) (lf 90117) (lf 90117)) (node (lf 57727112241189) (lf 109962437656616) (lf 57727112241189) (lf 57727112241189)) (node (lf 46734412161093) (lf 1130504670667014152) (lf 46734412161093) (lf 46734412161093)) (node (lf 132506789159081) (lf 1153035862943596552) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 900812293645844612) (lf 3375485) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7449468943) (lf 13690896460) (lf 7449468943) (lf 7449468943)) (node (lf 130305886822541) (lf 1130537656418992142) (lf 130305886822541) (lf 130305886822541)) (node (lf 9372026984762366017710) (lf 6789140491931134230550) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 85771907383428) (lf 918823944785068062) (lf 85771907383428) (lf 85771907383428)) (node (lf 6936804533563976614036) (lf 783718699776720936) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1827037) (lf 1130534359360454692) (lf 1827037) (lf 1827037)) (node (lf 135805995245751) (lf 9076734940747651481668) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 8191210140077751713934) (lf 963875884313002048) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564843) (lf 7527172397661583638574) (lf 1564843) (lf 1564843)) (node (lf 1925349) (lf 1130533264412213352) (lf 1925349) (lf 1925349)) (lf 17249050849))) (node (node (node (lf 1089541) (lf 3227973) (lf 1089541) (lf 1089541)) (node (lf 57728185999369) (lf 123156845821996) (lf 57728185999369) (lf 57728185999369)) (node (lf 15503909065) (lf 140754333794312) (lf 15503909065) (lf 15503909065)) (node (lf 62129722662989) (lf 8707538819708075819020) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 9887797112474035109892) (lf 10603749406) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 4362461229) (lf 138553498501216) (lf 4362461229) (lf 4362461229)) (node (lf 1712209) (lf 936833944576983060) (lf 1712209) (lf 1712209)) (node (lf 141303419363537) (lf 9076861016248450646038) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 100615985488007) (lf 1080956277062172707) (lf 100615985488007) (lf 100615985488007)) (node (lf 93696104730989123407757334) (lf 8265042157312772997160) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510321741) (lf 1130534359494672422) (lf 6510321741) (lf 6510321741)) (node (lf 1153056760913526968) (lf 8781713156148537688168) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 1351843) (lf 138546787287107) (lf 1351843) (lf 1351843)) (node (lf 8389107765) (lf 9298059832039456702516) (lf 8389107765) (lf 8389107765)) (node (lf 7315693637) (lf 140753461534830) (lf 7315693637) (lf 7315693637)) (lf 3318163))) (node (node (node (lf 11074117765) (lf 3514795) (lf 11074117765) (lf 11074117765)) (node (lf 1044936279962452104) (lf 109963242962996) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14027399365) (lf 1130517865075179532) (lf 14027399365) (lf 14027399365)) (node (lf 139104396091597) (lf 1153022669206519822) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 25840603750411) (lf 1335380) (lf 25840603750411) (lf 25840603750411)) (node (lf 7717969971) (lf 7379562406379015110684) (lf 7717969971) (lf 7717969971)) (node (lf 132506252353737) (lf 1130494776001740822) (lf 132506252353737) (lf 132506252353737)) (node (lf 9224480056519836713138) (lf 8560226089090658467876) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 466965) (lf 819750800632234030) (lf 466965) (lf 466965)) (node (lf 1515577) (lf 783720898799976492) (lf 1515577) (lf 1515577)) (node (lf 8523620447) (lf 1130534360702631992) (lf 8523620447) (lf 8523620447)) (lf 14020088513050675347516)) (node (node (lf 99517413499013) (lf 94568469331996) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592303) (lf 9298059838636526469184) (lf 4362592303) (lf 4362592303)) (node (lf 1892455) (lf 7674512142180183867400) (lf 1892455) (lf 1892455)) (lf 3424537))) (node (node (node (lf 1122439) (lf 3162479) (lf 1122439) (lf 1122439)) (node (lf 7315234853) (lf 139650191573046) (lf 7315234853) (lf 7315234853)) (node (lf 1663115) (lf 1130493675953225742) (lf 1663115) (lf 1663115)) (node (lf 69826438324271) (lf 8560117993903508357140) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10134659219) (lf 819744752848519196) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337380) (lf 9298059819944828796958) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14967038103) (lf 1130538756467507222) (lf 14967038103) (lf 14967038103)) (node (lf 2023543) (lf 1153052357631524902) (lf 2023543) (lf 2023543))) (node (node (lf 12684861589) (lf 1008905283517022260) (lf 12684861589) (lf 12684861589)) (node (lf 12416639145) (lf 9371846803936382615596) (lf 12416639145) (lf 12416639145)) (node (lf 1585320401457348688) (lf 1130537660042870852) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 9445881521099734106334)) (node (node (lf 88859811120685952352403462) (lf 98966650126366) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819226783) (lf 85221278965768) (lf 12819226783) (lf 12819226783)) (node (lf 1892519) (lf 6789149491433807593480) (lf 1892519) (lf 1892519)) (lf 3309861)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506487) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833174537) (lf 123156577386536) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681115941660810297348) (lf 1130517864806744072) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449976939) (lf 9076861008551869251592) (lf 7449976939) (lf 7449976939))) (node (node (lf 1006739467) (lf 3506557) (lf 1006739467) (lf 1006739467)) (node (lf 96218744414351) (lf 138552156323916) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898132620) (lf 140754333843470) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856913489) (lf 1153011674626949142) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 98966516703364) (lf 1134996726899245086) (lf 98966516703364) (lf 98966516703364)) (node (lf 9002857884217955877012) (lf 6715425583125804515368) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810587) (lf 140754334023716) (lf 1810587) (lf 1810587)) (node (lf 9372058511608756486326) (lf 9076861041537218084932) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 15101075613) (lf 1144019869408149568) (lf 15101075613) (lf 15101075613)) (node (lf 1466523) (lf 918829987132964910) (lf 1466523) (lf 1466523)) (node (lf 1990887) (lf 1130538761970434152) (lf 1990887) (lf 1990887)) (lf 141304224555201))) (node (node (node (lf 4630585349) (lf 3162443) (lf 4630585349) (lf 4630585349)) (node (lf 101716168335497) (lf 98967723868206) (lf 101716168335497) (lf 101716168335497)) (node (lf 126458200129670) (lf 1130484879725854732) (lf 126458200129670) (lf 126458200129670)) (node (lf 68726792233005) (lf 8707601870102859120652) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112711552835723) (lf 11543273516) (lf 112711552835723) (lf 112711552835723)) (node (lf 7583834159) (lf 139654889193596) (lf 7583834159) (lf 7583834159)) (node (lf 12396716473473078755400) (lf 1062934734143586324) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 9445818464107210014928) (lf 6789149506826970382372) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 819742003734659206) (lf 783720904101576748) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135802102669479) (lf 918826688598081576) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389369941) (lf 1130538757541249062) (lf 8389369941) (lf 8389369941)) (node (lf 140753864818872) (lf 1153055660864077932) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 1351717) (lf 1135024764781297750) (lf 1351717) (lf 1351717)) (node (lf 12953559221) (lf 8855446060660679245876) (lf 12953559221) (lf 12953559221)) (node (lf 6778560549) (lf 140753998405750) (lf 6778560549) (lf 6778560549)) (lf 3178761))) (node (node (node (lf 13221798021) (lf 3260771) (lf 13221798021) (lf 13221798021)) (node (lf 11745468587) (lf 123157382692916) (lf 11745468587) (lf 11745468587)) (node (lf 14027399305) (lf 1130533258238197772) (lf 14027399305) (lf 14027399305)) (node (lf 139104127590573) (lf 6789077440436839301140) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9961448981879698046982) (lf 15033720928) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12282388627) (lf 6420241643651337650206) (lf 12282388627) (lf 12282388627)) (node (lf 16309182611) (lf 1130511268676403222) (lf 16309182611) (lf 16309182611)) (node (lf 68727329169461) (lf 9076734923155465437220) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 237595) (lf 900815593925050414) (lf 237595) (lf 237595)) (node (lf 35737953558569) (lf 810742496564248620) (lf 35737953558569) (lf 35737953558569)) (node (lf 8523603999) (lf 1130538758749208632) (lf 8523603999) (lf 8523603999)) (lf 141304224719085)) (node (node (lf 6641602578041397330052) (lf 105563585773596) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228309023) (lf 8855446067257749012544) (lf 4228309023) (lf 4228309023)) (node (lf 7986864231) (lf 6051207670890045292552) (lf 7986864231) (lf 7986864231)) (lf 3473693))) (node (node (node (lf 11208417415) (lf 3482023) (lf 11208417415) (lf 11208417415)) (node (lf 130304812884133) (lf 117660629778496) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535388872717) (lf 1130504671069667342) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194343) (lf 1153022669609173012) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161207443) (lf 85767544659996) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740181) (lf 6420241649148895789096) (lf 101716973740181) (lf 101716973740181)) (node (lf 5839167561) (lf 1130494776941264932) (lf 5839167561) (lf 5839167561)) (node (lf 13798700558169410289718) (lf 1153029269094957112) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 8117414155484147122316) (lf 900819991971561526) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953526441) (lf 8855446056262632734764) (lf 12953526441) (lf 12953526441)) (node (lf 17248821469) (lf 140754334285892) (lf 17248821469) (lf 17248821469)) (lf 9408965512754617893054)) (node (node (lf 127005875314855) (lf 112160789856286) (lf 127005875314855) (lf 127005875314855)) (node (lf 4362575929) (lf 1130480481410842632) (lf 4362575929) (lf 4362575929)) (node (lf 13282160193960349040680) (lf 7231952413996934955016) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3227943)))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 1335429) (lf 1335429)) (node (lf 2751766537) (lf 95669054717996) (lf 2751766537) (lf 2751766537)) (node (lf 125358017413317) (lf 1130533257969762312) (lf 125358017413317) (lf 125358017413317)) (node (lf 15906726059) (lf 1153056753664835592) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476770955) (lf 3408255) (lf 11476770955) (lf 11476770955)) (node (lf 131403384938639) (lf 16107044948) (lf 131403384938639) (lf 131403384938639)) (node (lf 1827025) (lf 1130493676355878932) (lf 1827025) (lf 1827025)) (node (lf 7584194665) (lf 7231952421693516349462) (lf 7584194665) (lf 7584194665))) (node (node (lf 5838725143) (lf 783718698635870248) (lf 5838725143) (lf 5838725143)) (node (lf 65424767508519) (lf 7379517376979811090472) (lf 65424767508519) (lf 65424767508519)) (node (lf 1826971) (lf 1130511269750145062) (lf 1826971) (lf 1826971)) (node (lf 17249001705) (lf 8707908152260916215888) (lf 17249001705) (lf 17249001705))) (node (node (lf 123158188507292) (lf 112161125466188) (lf 123158188507292) (lf 123158188507292)) (node (lf 2056347) (lf 7379517383576880857140) (lf 2056347) (lf 2056347)) (node (lf 1990819) (lf 1130537662727225452) (lf 1990819) (lf 1990819)) (lf 141303419248833))) (node (node (node (lf 2483200005) (lf 3359067) (lf 2483200005) (lf 2483200005)) (node (lf 128105521160357) (lf 112161863598126) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535120437257) (lf 1130493675819008012) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507057873101) (lf 8560226075896518934540) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 112711552966797) (lf 12214362166) (lf 112711552966797) (lf 112711552966797)) (node (lf 7583834153) (lf 7379472334386467536924) (lf 7583834153) (lf 7583834153)) (node (lf 15101206733) (lf 1130537656821645332) (lf 15101206733) (lf 15101206733)) (node (lf 1153054011597586640) (lf 1153012775078117412) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 963870386419851398) (lf 900814494413422636) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105015642742935) (lf 1134999473396285480) (lf 105015642742935) (lf 105015642742935)) (node (lf 8389369885) (lf 1130511270958104632) (lf 8389369885) (lf 8389369885)) (lf 2072827)) (node (node (lf 88255274414891845003001860) (lf 1080987066810892384) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12685058221) (lf 900819986669961270) (lf 12685058221) (lf 12685058221)) (node (lf 15638241445) (lf 6789032397843495747592) (lf 15638241445) (lf 15638241445)) (lf 3326217))) (node (node (node (lf 1543577607) (lf 3228009) (lf 1543577607) (lf 1543577607)) (node (lf 15772016811) (lf 105565330604086) (lf 15772016811) (lf 15772016811)) (node (lf 128106595131529) (lf 1130537656284774412) (lf 128106595131529) (lf 128106595131529)) (node (lf 9298240007368016167084) (lf 6789140490831622602772) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 96217938911367) (lf 16912449603) (lf 96217938911367) (lf 96217938911367)) (node (lf 1482805) (lf 9297933719155262193694) (lf 1482805) (lf 1482805)) (node (lf 5704818709) (lf 1130531059885998102) (lf 5704818709) (lf 5704818709)) (node (lf 112434676543674628493180980) (lf 1153051257985663012) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1269907) (lf 1008901984982138926) (lf 1269907) (lf 1269907)) (node (lf 4362543157) (lf 9297978762848117375020) (lf 4362543157) (lf 4362543157)) (node (lf 15101321375) (lf 1130517868833275972) (lf 15101321375) (lf 15101321375)) (lf 9445872513900345000124)) (node (node (lf 8412526040113556504708) (lf 117658213859356) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523341855) (lf 1135017065582329928) (lf 8523341855) (lf 8523341855)) (node (lf 16577798375) (lf 1153003977105915912) (lf 16577798375) (lf 16577798375)) (lf 3408159))) (node (node (node (lf 4899020807) (lf 3309941) (lf 4899020807) (lf 4899020807)) (node (lf 1062944631225090188) (lf 139650862661696) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344827939109294114897932) (lf 1130517865209397262) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175194287) (lf 8707800032884510294036) (lf 16175194287) (lf 16175194287))) (node (node (lf 1946329107) (lf 1134996726765027356) (lf 1946329107) (lf 1946329107)) (node (lf 103916265447573) (lf 7527046293573482151976) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510256201) (lf 1130511269615927332) (lf 6510256201) (lf 6510256201)) (node (lf 17114783975) (lf 1153035866164822072) (lf 17114783975) (lf 17114783975))) (node (node (lf 10551816850382935736334) (lf 963870386754863158) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 417835) (lf 7084369475098456277038) (lf 417835) (lf 417835)) (node (lf 876645) (lf 1130533262801600592) (lf 876645) (lf 876645)) (lf 141304359002305)) (node (node (lf 8486322024707362447522) (lf 131951999451166) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12953559225) (lf 1130484879457419272) (lf 12953559225) (lf 12953559225)) (node (lf 13282160193960214593576) (lf 7674728314962298044424) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3162411)))) (node (node (node (node (lf 1204363) (lf 3522881) (lf 1204363) (lf 1204363)) (node (lf 57727112224777) (lf 109962706092076) (lf 57727112224777) (lf 57727112224777)) (node (lf 125358017388676) (lf 1130537656016338952) (lf 125358017388676) (lf 125358017388676)) (node (lf 1941613) (lf 7231790286609372577804) (lf 1941613) (lf 1941613))) (node (node (lf 42333143932939) (lf 100066497421366) (lf 42333143932939) (lf 42333143932939)) (node (lf 1071961176664260750) (lf 131955757547606) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1663119) (lf 828743703551475732) (lf 1663119) (lf 1663119)) (node (lf 141303419363565) (lf 9076680872263355498518) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 47832447049751) (lf 900812295390167080) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424633159703) (lf 8855301938875533361192) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056395) (lf 1130531060959739942) (lf 2056395) (lf 2056395)) (node (lf 17248985273) (lf 1153049061915164752) (lf 17248985273) (lf 17248985273))) (node (node (lf 303139) (lf 117653516222531) (lf 303139) (lf 303139)) (node (lf 4362575901) (lf 8855301945472603127860) (lf 4362575901) (lf 4362575901)) (node (lf 7852597349) (lf 1099009161364930670) (lf 7852597349) (lf 7852597349)) (lf 3195139))) (node (node (node (lf 10000343173) (lf 3318163) (lf 10000343173) (lf 10000343173)) (node (lf 1044936279962468516) (lf 138550143057966) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7047094345) (lf 1130504670935449612) (lf 7047094345) (lf 7047094345)) (node (lf 130307900154029) (lf 1153003977508569102) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 918828892453707914) (lf 13423108168) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1369155863667130408) (lf 7084333436405832597532) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 16175079633) (lf 140754333892628) (lf 16175079633) (lf 16175079633)) (node (lf 16443662515) (lf 9002839860469435924516) (lf 16443662515) (lf 16443662515))) (node (node (lf 188425) (lf 1080958476085649452) (lf 188425) (lf 188425)) (node (lf 9076653869361651925142) (lf 6715398563727063498796) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353229) (lf 1130531062167699512) (lf 16980353229) (lf 16980353229)) (lf 2072701)) (node (node (lf 125905692598437) (lf 1144046257687216240) (lf 125905692598437) (lf 125905692598437)) (node (lf 16980091053) (lf 9298077847537477845046) (lf 16980091053) (lf 16980091053)) (node (lf 16443547845) (lf 1152998479547695112) (lf 16443547845) (lf 16443547845)) (lf 3162383))) (node (node (node (lf 2617434119) (lf 3195245) (lf 2617434119) (lf 2617434119)) (node (lf 7315234859) (lf 117659958689846) (lf 7315234859) (lf 7315234859)) (node (lf 1679563) (lf 698139315632504846) (lf 1679563) (lf 1679563)) (node (lf 9298240007367613317292) (lf 6789149498030877360148) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 783713206178758790) (lf 756694358065217564) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64325255864341) (lf 7379517371482252951582) (lf 64325255864341) (lf 64325255864341)) (node (lf 7986667543) (lf 1130534358420930582) (lf 7986667543) (lf 7986667543)) (node (lf 16980549861) (lf 1153022670817132582) (lf 16980549861) (lf 16980549861))) (node (node (lf 10478164998020038606868) (lf 864790095440904244) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 101717107974313) (lf 7527172396562072010796) (lf 101717107974313) (lf 101717107974313)) (node (lf 2089183) (lf 1130533261996294212) (lf 2089183) (lf 2089183)) (lf 14093884496544902398014)) (node (node (lf 88858040197222780681601030) (lf 139648446742556) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 17114341567) (lf 1080976068271833164) (lf 17114341567) (lf 17114341567)) (node (lf 1958119) (lf 8560027915313891016712) (lf 1958119) (lf 1958119)) (lf 3178789))) (node (node (node (lf 110512261111941) (lf 3342711) (lf 110512261111941) (lf 110512261111941)) (node (lf 1433647) (lf 123158724870216) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 1130533258372415502) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718439) (lf 1153049057888632852) (lf 17114718439) (lf 17114718439))) (node (node (lf 46732801187861) (lf 783715955963707422) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702591025301) (lf 9297933724652820332584) (lf 134702591025301) (lf 134702591025301)) (node (lf 778333) (lf 1130531060825522212) (lf 778333) (lf 778333)) (node (lf 16577781943) (lf 1153055657374416952) (lf 16577781943) (lf 16577781943))) (node (node (lf 10671546511) (lf 1144014371850010678) (lf 10671546511) (lf 10671546511)) (node (lf 1548459) (lf 7379562416274619760686) (lf 1548459) (lf 1548459)) (node (lf 843843) (lf 1130537660848177232) (lf 843843) (lf 843843)) (lf 141304358904033)) (node (node (lf 1384489) (lf 95668786282536) (lf 1384489) (lf 1384489)) (node (lf 565315) (lf 1130493675550572552) (lf 565315) (lf 565315)) (node (lf 15638241481) (lf 1153029265873731592) (lf 15638241481) (lf 15638241481)) (lf 3211569))))) (node (node (node (node (node (lf 286725) (lf 3506485) (lf 286725) (lf 286725)) (node (lf 3825541159) (lf 112161460944936) (lf 3825541159) (lf 3825541159)) (node (lf 97926681115943860034904130) (lf 882790748243132424) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638012073) (lf 8707908112678497615880) (lf 15638012073) (lf 15638012073))) (node (node (lf 109962438189190) (lf 3391869) (lf 109962438189190) (lf 109962438189190)) (node (lf 25841409253391) (lf 117661435084876) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854109071898132676) (lf 1107970730014720014) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1974385) (lf 7674584207470803320854) (lf 1974385) (lf 1974385))) (node (node (lf 98966516703378) (lf 89620801552414) (lf 98966516703378) (lf 98966516703378)) (node (lf 9002857885867424759972) (lf 7895990182247599030312) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810643) (lf 1130537657895387172) (lf 1810643) (lf 1810643)) (node (lf 140204310323415) (lf 1153035866970128452) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 12953313437) (lf 963875879145463872) (lf 12953313437) (lf 12953313437)) (node (lf 1564827) (lf 900815588623450158) (lf 1564827) (lf 1564827)) (node (lf 1990885) (lf 1071984265065775208) (lf 1990885) (lf 1990885)) (lf 17249050817))) (node (node (node (lf 872488965) (lf 3260741) (lf 872488965) (lf 872488965)) (node (lf 101716168335525) (lf 131952938975276) (lf 101716168335525) (lf 101716168335525)) (node (lf 1892567) (lf 698136016963354636) (lf 1892567) (lf 1892567)) (node (lf 68727060930637) (lf 1153003977374351372) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9887797121270128132100) (lf 11275624488) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7583686701) (lf 139653010145376) (lf 7583686701) (lf 7583686701)) (node (lf 53331750395977) (lf 1130517865612050452) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303419347177) (lf 1153051257046138902) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 118208171532423) (lf 1080956280485314600) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107957927) (lf 8855337967672552390696) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389402717) (lf 1098969578946330662) (lf 8389402717) (lf 8389402717)) (node (lf 140753999134904) (lf 9076861061328427384936) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 1368227) (lf 139648916504660) (lf 1368227) (lf 1368227)) (node (lf 4094009373) (lf 9371846808334429126708) (lf 4094009373) (lf 4094009373)) (node (lf 7315693605) (lf 140754334629998) (lf 7315693605) (lf 7315693605)) (lf 3350935))) (node (node (node (lf 13221601413) (lf 3539297) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 112162266251316) (lf 1400875) (lf 1400875)) (node (lf 15638012101) (lf 1044920335097200652) (lf 15638012101) (lf 15638012101)) (node (lf 139104396091565) (lf 9076861011850404134926) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9961448981879698046982) (lf 688195) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12282405043) (lf 900805693018800156) (lf 12282405043) (lf 12282405043)) (node (lf 1080987069898653896) (lf 828747553654112278) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 2007157) (lf 8707800041680603316260) (lf 2007157) (lf 2007157))) (node (node (lf 466953) (lf 819750794189783086) (lf 466953) (lf 466953)) (node (lf 35737953558581) (lf 8855220876281263800364) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510338079) (lf 1098979474550980664) (lf 6510338079) (lf 6510338079)) (lf 14020088513050675216444)) (node (node (lf 125906229502117) (lf 95667980976156) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592287) (lf 9371846814931498893376) (lf 4362592287) (lf 4362592287)) (node (lf 7449944167) (lf 8559955857719852957704) (lf 7449944167) (lf 7449944167)) (lf 3375389))) (node (node (node (lf 10134610055) (lf 3244399) (lf 10134610055) (lf 10134610055)) (node (lf 7315234829) (lf 109964048269376) (lf 7315234829) (lf 7315234829)) (node (lf 1679437) (lf 747682759824424974) (lf 1679437) (lf 1679437)) (node (lf 13503521126143666995246) (lf 8707691946493453205524) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 12013707411) (lf 819740898585133084) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593337364) (lf 8855355976573503766558) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16577650839) (lf 140747891458070) (lf 16577650839) (lf 16577650839)) (node (lf 69826975260727) (lf 1153055656166457382) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 14832345237) (lf 1135006073083625524) (lf 14832345237) (lf 14832345237)) (node (lf 106115288703145) (lf 918828887621337132) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101321425) (lf 1107993270875504708) (lf 15101321425) (lf 15101321425)) (lf 9445881521099734106302)) (node (node (lf 100617059377319) (lf 100066161770526) (lf 100617059377319) (lf 100617059377319)) (node (lf 17114325167) (lf 138004279394331) (lf 17114325167) (lf 17114325167)) (node (lf 1908841) (lf 7674593206973476683784) (lf 1908841) (lf 1908841)) (lf 3326245)))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 1106053) (lf 1106053)) (node (lf 57728185999399) (lf 131952670539816) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681115943859833552900) (lf 1044920334828765192) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449960491) (lf 1153051256106614792) (lf 7449960491) (lf 7449960491))) (node (node (lf 2885787659) (lf 3539325) (lf 2885787659) (lf 2885787659)) (node (lf 131403384971431) (lf 139651667968076) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707854107422429315212) (lf 698140415546802196) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584211049) (lf 6789149499130388987926) (lf 7584211049) (lf 7584211049))) (node (node (lf 1237015) (lf 1144003926154002462) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424645268) (lf 7379508369780556333096) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1827027) (lf 828753601303609382) (lf 1827027) (lf 1827027)) (node (lf 17249001717) (lf 1153051260133146692) (lf 17249001717) (lf 17249001717))) (node (node (lf 12886196380) (lf 1144019866924638272) (lf 12886196380) (lf 12886196380)) (node (lf 2056371) (lf 7896125293534955274286) (lf 2056371) (lf 2056371)) (node (lf 1892515) (lf 140754334580840) (lf 1892515) (lf 1892515)) (lf 17248952545))) (node (node (node (lf 1409392645) (lf 3457357) (lf 1409392645) (lf 1409392645)) (node (lf 128105521160359) (lf 100067235512366) (lf 128105521160359) (lf 128105521160359)) (node (lf 1646665) (lf 698140415009931276) (lf 1646665) (lf 1646665)) (node (lf 110016824881924623630630956) (lf 1153011673955860492) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 95118293049477) (lf 11678277678) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362444841) (lf 6346436651858344083484) (lf 4362444841) (lf 4362444841)) (node (lf 1513271052884082760) (lf 1130533258775068692) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 1085498367919587536) (lf 7674593222366639472676) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 963857191810515078) (lf 810742501865848876) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 135802102669463) (lf 8855355982071061905448) (lf 135802102669463) (lf 135802102669463)) (node (lf 6241820701) (lf 140748629696550) (lf 6241820701) (lf 6241820701)) (node (lf 2056315) (lf 1153056760375722092) (lf 2056315) (lf 2056315))) (node (node (lf 29140078370853) (lf 1135024762163740739) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953559213) (lf 7379562420672666271798) (lf 12953559213) (lf 12953559213)) (node (lf 15906709733) (lf 140754334695542) (lf 15906709733) (lf 15906709733)) (lf 3211529))) (node (node (node (lf 7231862348606289805445) (lf 3342691) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11611234443) (lf 131953475846196) (lf 11611234443) (lf 11611234443)) (node (lf 15638012041) (lf 1071941932861472780) (lf 15638012041) (lf 15638012041)) (node (lf 130307497500845) (lf 7674521155976508391444) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 96217938911371) (lf 15033172035) (lf 96217938911371) (lf 96217938911371)) (node (lf 16308953267) (lf 7379472335485979164702) (lf 16308953267) (lf 16308953267)) (node (lf 133055269986450) (lf 936833944711200790) (lf 133055269986450) (lf 133055269986450)) (node (lf 13724936101522781798484) (lf 1153035864822644772) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 253979) (lf 900815587818102830) (lf 253979) (lf 253979)) (node (lf 4362543159) (lf 8264952087519248678956) (lf 4362543159) (lf 4362543159)) (node (lf 15101321431) (lf 140749837656120) (lf 15101321431) (lf 15101321431)) (lf 139104664527069)) (node (node (lf 8412526040113757855906) (lf 109961632350236) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8523341879) (lf 918844280784126024) (lf 8523341879) (lf 8523341879)) (node (lf 7449927719) (lf 6789077433839769534472) (lf 7449927719) (lf 7449927719)) (lf 3490077))) (node (node (node (lf 1237127) (lf 3178869) (lf 1237127) (lf 1237127)) (node (lf 130303739076749) (lf 123158187999296) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162573) (lf 882790748645785614) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507192058031) (lf 7674728321559367811092) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161436819) (lf 963856087936163868) (lf 14161436819) (lf 14161436819)) (node (lf 134702591025331) (lf 6641602578033813061672) (lf 134702591025331) (lf 134702591025331)) (node (lf 712789) (lf 828752501791981604) (lf 712789) (lf 712789)) (node (lf 17114783987) (lf 8560226100085774745656) (lf 17114783987) (lf 17114783987))) (node (node (lf 1302559) (lf 918834390481076278) (lf 1302559) (lf 1302559)) (node (lf 864792845495992488) (lf 7084360467899201519662) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 17248821457) (lf 1044949473161969744) (lf 17248821457) (lf 17248821457)) (lf 17249067261)) (node (node (lf 100617059360903) (lf 10603888670) (lf 100617059360903) (lf 100617059360903)) (node (lf 1441187619047702584) (lf 698136016694919176) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 108807456308923179341512744) (lf 7674674271766769500168) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3260711)))) (node (node (node (node (lf 1138823) (lf 3375425) (lf 1138823) (lf 1138823)) (node (lf 7046766629) (lf 98967589650476) (lf 7046766629) (lf 7046766629)) (node (lf 112163609419908) (lf 1071941932593037320) (lf 112163609419908) (lf 112163609419908)) (node (lf 16040943819) (lf 5534689831825006821388) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476787339) (lf 3441023) (lf 11476787339) (lf 11476787339)) (node (lf 855780147877691534) (lf 16912449620) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1958097) (lf 747682760227078164) (lf 1958097) (lf 1958097)) (node (lf 7584194641) (lf 7674674279463350894614) (lf 7584194641) (lf 7584194641))) (node (node (lf 5838921751) (lf 810740302842593320) (lf 5838921751) (lf 5838921751)) (node (lf 65424767508503) (lf 7896026211044618059816) (lf 65424767508503) (lf 65424767508503)) (node (lf 1728715) (lf 936839992360697894) (lf 1728715) (lf 1728715)) (node (lf 17249001657) (lf 8781695128555888640080) (lf 17249001657) (lf 17249001657))) (node (node (lf 15033958558) (lf 1008918477656555596) (lf 15033958558) (lf 15033958558)) (node (lf 9224227824150015983770) (lf 819754093865517108) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1089999768121016482) (lf 1108015261108060268) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 9482770506746634698944))) (node (node (node (lf 4630683653) (lf 3391835) (lf 4630683653) (lf 4630683653)) (node (lf 128104447385737) (lf 11677630510) (lf 128104447385737) (lf 128104447385737)) (node (lf 7047028805) (lf 747682759690207244) (lf 7047028805) (lf 7047028805)) (node (lf 132507057873069) (lf 8707800028486463782924) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 774704907278172292) (lf 12886237248) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1369129474180087848) (lf 7527046286976412385308) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 16174948557) (lf 1107970730417373204) (lf 16174948557) (lf 16174948557)) (node (lf 7986913395) (lf 7231952429390097743908) (lf 7986913395) (lf 7986913395))) (node (node (lf 1543675913) (lf 918828892922937388) (lf 1543675913) (lf 1543675913)) (node (lf 135801968320663) (lf 8855401018067335692328) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101305037) (lf 936849887965347896) (lf 15101305037) (lf 15101305037)) (lf 2089211)) (node (node (lf 88255274414894044026257412) (lf 1135030262339436640) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12685058205) (lf 7896107283534492270646) (lf 12685058205) (lf 12685058205)) (node (lf 16443613413) (lf 7231754255613330292744) (lf 16443613413) (lf 16443613413)) (lf 3178765))) (node (node (node (lf 2617319431) (lf 3309929) (lf 2617319431) (lf 2617319431)) (node (lf 8633859947400709554314) (lf 109963377180726) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107132035209) (lf 1107970729880502284) (lf 128107132035209) (lf 128107132035209)) (node (lf 8855504637150434525356) (lf 7674584206371291693076) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10671480967) (lf 17046986878) (lf 10671480967) (lf 10671480967)) (node (lf 64324987412517) (lf 6715398556030482104350) (lf 64324987412517) (lf 64324987412517)) (node (lf 7852433429) (lf 1062934734277804054) (lf 7852433429) (lf 7852433429)) (node (lf 13724936101521842143284) (lf 1153052357497307172) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1269899) (lf 1135002774548742190) (lf 1269899) (lf 1269899)) (node (lf 3825639465) (lf 7379562415175108132908) (lf 3825639465) (lf 3825639465)) (node (lf 1827031) (lf 1044942876092203076) (lf 1827031) (lf 1827031)) (lf 9445872513899808129212)) (node (node (lf 1368103) (lf 123155772080156) (lf 1368103) (lf 1368103)) (node (lf 12953575607) (lf 1144024264971288648) (lf 12953575607) (lf 12953575607)) (node (lf 1908967) (lf 6125057697579801018376) (lf 1908967) (lf 1908967)) (lf 3440927))) (node (node (node (lf 4899282953) (lf 3162487) (lf 4899282953) (lf 4899282953)) (node (lf 1062952877763674252) (lf 112163608428616) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130306155323595) (lf 1044920335231418382) (lf 130306155323595) (lf 130306155323595)) (node (lf 17114718443) (lf 9002947938064399990804) (lf 17114718443) (lf 17114718443))) (node (node (lf 3557007381) (lf 1144003926019784732) (lf 3557007381) (lf 3557007381)) (node (lf 134702859493557) (lf 774711500521963560) (lf 134702859493557) (lf 134702859493557)) (node (lf 794709) (lf 936838892849070116) (lf 794709) (lf 794709)) (node (lf 17114783959) (lf 9076861034940148318264) (lf 17114783959) (lf 17114783959))) (node (node (lf 10551960982613777399830) (lf 1008906383028650038) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 94905178124558540946620442) (lf 7379517380278345973806) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 942181) (lf 1071971070926241872) (lf 942181) (lf 942181)) (lf 17249067249)) (node (node (lf 8486285992611741450374) (lf 138549069316126) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17248559293) (lf 698140414741495816) (lf 17248559293) (lf 17248559293)) (node (lf 16175145191) (lf 8560172030501967134728) (lf 16175145191) (lf 16175145191)) (lf 3195179)))) (node (node (node (node (lf 1335435) (lf 3547567) (lf 1335435) (lf 1335435)) (node (lf 3825541129) (lf 112161729380396) (lf 3825541129) (lf 3825541129)) (node (lf 1761481) (lf 1107970729612066824) (lf 1761481) (lf 1761481)) (node (lf 68727060930667) (lf 8707529812508821061644) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 24740957888517) (lf 10940022812) (lf 24740957888517) (lf 24740957888517)) (node (lf 1071961176664227982) (lf 138552827412566) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1826959) (lf 1130504671472320532) (lf 1826959) (lf 1826959)) (node (lf 132507192107217) (lf 1153029266813255702) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 100615985488019) (lf 918826693899681832) (lf 100615985488019) (lf 100615985488019)) (node (lf 93694038668630720082395158) (lf 7527172394363048755240) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1663131) (lf 1062940781927301158) (lf 1663131) (lf 1663131)) (node (lf 16443580601) (lf 8781713142954398154832) (lf 16443580601) (lf 16443580601))) (node (node (lf 319523) (lf 123156241842260) (lf 319523) (lf 319523)) (node (lf 8389140541) (lf 7527172400960118521908) (lf 8389140541) (lf 8389140541)) (node (lf 7047258181) (lf 1130537662861443182) (lf 7047258181) (lf 7047258181)) (lf 3219847))) (node (node (node (lf 11074084997) (lf 3375457) (lf 11074084997) (lf 11074084997)) (node (lf 1044928033423917192) (lf 139649654702126) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5436416009) (lf 882790748511567884) (lf 5436416009) (lf 5436416009)) (node (lf 139104396091621) (lf 7674584203072756809742) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7527046286980775231620) (lf 13422362691) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1369155863667114024) (lf 7527055294175667142684) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 123709085556937) (lf 738675561106538518) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577880275) (lf 1153022670682914852) (lf 16577880275) (lf 16577880275))) (node (node (lf 466967) (lf 1135001675037114412) (lf 466967) (lf 466967)) (node (lf 9076626847213796245654) (lf 7084333445201925619756) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832738461) (lf 1062950677531951160) (lf 14832738461) (lf 14832738461)) (lf 68727329366109)) (node (node (lf 99517145063557) (lf 1144052854756982908) (lf 99517145063557) (lf 99517145063557)) (node (lf 16980091037) (lf 7527172407557188288576) (lf 16980091037) (lf 16980091037)) (node (lf 16443547813) (lf 1152999579059339272) (lf 16443547813) (lf 16443547813)) (lf 3211535))) (node (node (node (lf 9597689991) (lf 3244397) (lf 9597689991) (lf 9597689991)) (node (lf 24741897609229) (lf 123157516910646) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772262603) (lf 698140415144149006) (lf 15772262603) (lf 15772262603)) (node (lf 1957999) (lf 9002758786880050085908) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 774708756574732316) (lf 1543675923) (lf 1543675923)) (node (lf 33538661720085) (lf 7527172388865490616350) (lf 33538661720085) (lf 33538661720085)) (node (lf 16577650899) (lf 1098963531296833558) (lf 16577650899) (lf 16577650899)) (node (lf 16980549813) (lf 8560226090190170095654) (lf 16980549813) (lf 16980549813))) (node (node (lf 10478164998020038606860) (lf 918833290969448500) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12416639157) (lf 900814489111822380) (lf 12416639157) (lf 12416639157)) (node (lf 1826975) (lf 1071964473856475204) (lf 1826975) (lf 1826975)) (lf 14093884496544365527102)) (node (node (lf 88859811120685952419553314) (lf 92369580261406) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12819292335) (lf 1135019264605585484) (lf 12819292335) (lf 12819292335)) (node (lf 16040911015) (lf 8707601867903835865096) (lf 16040911015) (lf 16040911015)) (lf 3195173))) (node (node (node (lf 92368171745412) (lf 3449251) (lf 92368171745412) (lf 92368171745412)) (node (lf 3154468903) (lf 131954818023496) (lf 3154468903) (lf 3154468903)) (node (lf 130306155323533) (lf 1071941932995690510) (lf 130306155323533) (lf 130306155323533)) (node (lf 140203773452463) (lf 9076861015148939018260) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 99516339626131) (lf 810737553727979550) (lf 99516339626131) (lf 99516339626131)) (node (lf 103915996881045) (lf 6715398561528040243240) (lf 103915996881045) (lf 103915996881045)) (node (lf 761931) (lf 1062939682415673380) (lf 761931) (lf 761931)) (node (lf 16577650871) (lf 8560226106682844512324) (lf 16577650871) (lf 16577650871))) (node (node (lf 12819095703) (lf 900825489529700416) (lf 12819095703) (lf 12819095703)) (node (lf 1548443) (lf 7527136368864564609070) (lf 1548443) (lf 1548443)) (node (lf 942187) (lf 1130538760359821392) (lf 942187) (lf 942187)) (lf 141304358904001)) (node (node (lf 2751782949) (lf 98967321215016) (lf 2751782949) (lf 2751782949)) (node (lf 614467) (lf 747682759421771784) (lf 614467) (lf 614467)) (node (lf 15638241449) (lf 8560226073697495678984) (lf 15638241449) (lf 15638241449)) (lf 3244337))))) (node (node (node (node (node (lf 90119) (lf 3359031) (lf 90119) (lf 90119)) (node (lf 2751782921) (lf 11274977320) (lf 2751782921) (lf 2751782921)) (node (lf 97926090784102505085681668) (lf 1130511267736879112) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8855486620552901755048) (lf 1153049057083326472) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 109962438189188) (lf 3416479) (lf 109962438189188) (lf 109962438189188)) (node (lf 61026049810471) (lf 123158993305676) (lf 61026049810471) (lf 61026049810471)) (node (lf 8117504253868195217548) (lf 1130538755930636302) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856946281) (lf 8560027923010472411158) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 98966046916740) (lf 963859941058854942) (lf 98966046916740) (lf 98966046916740)) (node (lf 9002857885867424759956) (lf 8855220874082240544808) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810635) (lf 1130538757407031332) (lf 1810635) (lf 1810635)) (node (lf 140204310323383) (lf 9003056050843736145988) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 15100797085) (lf 1008911880586788928) (lf 15100797085) (lf 15100797085)) (node (lf 2056383) (lf 8855337970971087274030) (lf 2056383) (lf 2056383)) (node (lf 1876131) (lf 1130534363923857512) (lf 1876131) (lf 1876131)) (lf 141304224686305))) (node (node (node (lf 1409359877) (lf 3293509) (lf 1409359877) (lf 1409359877)) (node (lf 92919941079177) (lf 138550008840236) (lf 92919941079177) (lf 92919941079177)) (node (lf 1761415) (lf 698139315498287116) (lf 1761415) (lf 1761415)) (node (lf 68727060930605) (lf 6789140486433576091660) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 95118293049483) (lf 11274838056) (lf 95118293049483) (lf 95118293049483)) (node (lf 4362461225) (lf 138554572243056) (lf 4362461225) (lf 4362461225)) (node (lf 62127843418185) (lf 1044920335634071572) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057856721) (lf 1153052356557783062) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 118209782210711) (lf 1134999476013858856) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015777091751) (lf 9298059825442386935848) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510321693) (lf 1130537658029604902) (lf 6510321693) (lf 6510321693)) (node (lf 135256306679992) (lf 9076870070726705397868) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 1400995) (lf 139646433132611) (lf 1400995) (lf 1400995)) (node (lf 8389107757) (lf 1080962874132299828) (lf 8389107757) (lf 8389107757)) (node (lf 7852564549) (lf 1130538762775740532) (lf 7852564549) (lf 7852564549)) (lf 3514795))) (node (node (node (lf 11074183301) (lf 3162467) (lf 11074183301) (lf 11074183301)) (node (lf 3154485291) (lf 12080283700) (lf 3154485291) (lf 3154485291)) (node (lf 13490495625) (lf 1130531059214909452) (lf 13490495625) (lf 13490495625)) (node (lf 132507057627309) (lf 1153052356020912142) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1215988393071165446) (lf 14362632278) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 12148170899) (lf 8855337961075482624028) (lf 12148170899) (lf 12148170899)) (node (lf 16309215443) (lf 1130504671606538262) (lf 16309215443) (lf 16309215443)) (node (lf 68727329415221) (lf 8781587017975575740452) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1261038683465875464) (lf 864786796906020910) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 31339772813353) (lf 7379508371979579588652) (lf 31339772813353) (lf 31339772813353)) (node (lf 8523604055) (lf 1130537659237564472) (lf 8523604055) (lf 8523604055)) (lf 14020088513050138345532)) (node (node (lf 125905692565637) (lf 98966515908636) (lf 125905692565637) (lf 125905692565637)) (node (lf 8523358271) (lf 1080969471202066496) (lf 8523358271) (lf 8523358271)) (node (lf 7986815079) (lf 8707529810309797806088) (lf 7986815079) (lf 7986815079)) (lf 3391773))) (node (node (node (lf 11208351879) (lf 3285391) (lf 11208351879) (lf 11208351879)) (node (lf 59926403915789) (lf 112163071557696) (lf 59926403915789) (lf 59926403915789)) (node (lf 42336231399437) (lf 1130494775464869902) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194347) (lf 8781478922788425629716) (lf 16175194347) (lf 16175194347))) (node (node (lf 14161191059) (lf 864780749122306076) (lf 14161191059) (lf 14161191059)) (node (lf 93091568007182266614972436) (lf 9298077834343338311710) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1108007568553951382) (lf 140754333909014) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 69826975162423) (lf 7674728341350577111096) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 103914386137229) (lf 1144013272338382900) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953526453) (lf 8855355984270085161004) (lf 12953526453) (lf 12953526453)) (node (lf 17248821471) (lf 1130538759554515012) (lf 17248821471) (lf 17248821471)) (lf 9445881521099733975230)) (node (node (lf 96218610196615) (lf 105563719991326) (lf 96218610196615) (lf 96218610196615)) (node (lf 17114325151) (lf 17181925403) (lf 17114325151) (lf 17114325151)) (node (lf 62129453998121) (lf 8560036922513145774088) (lf 62129453998121) (lf 62129453998121)) (lf 3162407)))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 1138821) (lf 1138821)) (node (lf 57727112241161) (lf 138549740404776) (lf 57727112241161) (lf 57727112241161)) (node (lf 125907840344261) (lf 1130531058946473992) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040960235) (lf 1153052355618258952) (lf 16040960235) (lf 16040960235))) (node (node (lf 2885804043) (lf 3359103) (lf 2885804043) (lf 2885804043)) (node (lf 105015105872015) (lf 14362001492) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854109071898083468) (lf 1130485979774369812) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584211025) (lf 9076545764274534137878) (lf 7584211025) (lf 7584211025))) (node (node (lf 2080563219) (lf 774711505823563816) (lf 2080563219) (lf 2080563219)) (node (lf 1499191) (lf 810740297540993064) (lf 1499191) (lf 1499191)) (node (lf 1827019) (lf 1130504672680280102) (lf 1827019) (lf 1827019)) (node (lf 16577896681) (lf 1153052359644790852) (lf 16577896681) (lf 16577896681))) (node (node (lf 15033680028) (lf 918844286085726280) (lf 15033680028) (lf 15033680028)) (node (lf 1400987) (lf 8855355985369596788782) (lf 1400987) (lf 1400987)) (node (lf 1990891) (lf 1071986464089030764) (lf 1990891) (lf 1990891)) (lf 17248952513))) (node (node (node (lf 2483134469) (lf 3244369) (lf 2483134469) (lf 2483134469)) (node (lf 128104447402121) (lf 105564793733166) (lf 128104447402121) (lf 128104447402121)) (node (lf 5436416069) (lf 1130485979237498892) (lf 5436416069) (lf 5436416069)) (node (lf 110016382146554406048989228) (lf 8707691942095406694412) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 112710479093893) (lf 12080930868) (lf 112710479093893) (lf 112710479093893)) (node (lf 7583670313) (lf 7379454319987958022172) (lf 7583670313) (lf 7583670313)) (node (lf 1513271053890756684) (lf 1071941933398343700) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 1153054011731837136) (lf 8560036937906308562980) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 963870386419851410) (lf 819749701120606252) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 100617327796375) (lf 9298077839840896450600) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389369933) (lf 140754334040102) (lf 8389369933) (lf 8389369933)) (lf 1024123)) (node (node (lf 88253503491431971867082756) (lf 1144031964036055126) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953559197) (lf 8855301946572114755638) (lf 12953559197) (lf 12953559197)) (node (lf 16443580645) (lf 5460866824533992112136) (lf 16443580645) (lf 16443580645)) (lf 3227913))) (node (node (node (lf 1105927) (lf 3178857) (lf 1105927) (lf 1105927)) (node (lf 15772000427) (lf 138550545711156) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035269) (lf 1130534357749841932) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104127393965) (lf 9002686729286012026900) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10671480971) (lf 16107462768) (lf 10671480971) (lf 10671480971)) (node (lf 16308920467) (lf 7527046288075924013086) (lf 16308920467) (lf 16308920467)) (node (lf 5704933445) (lf 1130517865746268182) (lf 5704933445) (lf 5704933445)) (node (lf 13724936101522781667380) (lf 8781695104366632828964) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 1286299) (lf 918829992434565166) (lf 1286299) (lf 1286299)) (node (lf 3825655849) (lf 8855247897879028072492) (lf 3825655849) (lf 3825655849)) (node (lf 1843423) (lf 140754334187576) (lf 1843423) (lf 1843423)) (lf 9445872513900345131228)) (node (node (lf 8412490009117514285188) (lf 112160655638556) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228243487) (lf 8855355999663247949896) (lf 4228243487) (lf 4228243487)) (node (lf 7986798631) (lf 7674521149379438624776) (lf 7986798631) (lf 7986798631)) (lf 3522845))) (node (node (node (lf 1368199) (lf 3195253) (lf 1368199) (lf 1368199)) (node (lf 846771849111306380) (lf 131954281152576) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928551661581) (lf 1130511268139532302) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114734831) (lf 1153029266679037972) (lf 17114734831) (lf 17114734831))) (node (node (lf 7748434236364146507923) (lf 1008895937198424092) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 7084324435803647606824) (lf 99517816152213) (lf 99517816152213)) (node (lf 794711) (lf 1130504672546062372) (lf 794711) (lf 794711)) (node (lf 16577880279) (lf 9002947957855609290808) (lf 16577880279) (lf 16577880279))) (node (node (lf 34636696838159) (lf 100066497560630) (lf 34636696838159) (lf 34636696838159)) (node (lf 499763) (lf 810743596075876398) (lf 499763) (lf 499763)) (node (lf 1153045214564942032) (lf 1130531063778312272) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 141304359002353)) (node (node (lf 127005875364007) (lf 117658348077086) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953575609) (lf 1130481580922486792) (lf 12953575609) (lf 12953575609)) (node (lf 13282128667113555558440) (lf 8560117987306438590472) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3309863)))) (node (node (node (node (lf 1204359) (lf 3408193) (lf 1204359) (lf 1204359)) (node (lf 31338833158153) (lf 100067101294636) (lf 31338833158153) (lf 31338833158153)) (node (lf 1026932878649892996) (lf 1130534357481406472) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16040943787) (lf 6051198665889813790732) (lf 16040943787) (lf 16040943787))) (node (node (lf 7453250302387237781643) (lf 3506559) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176664260774) (lf 17046683732) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1712271) (lf 1130494775867523092) (lf 1712271) (lf 1712271)) (node (lf 7584161873) (lf 8707691947592964833302) (lf 7584161873) (lf 7584161873))) (node (node (lf 30238650327059) (lf 819747502097350696) (lf 30238650327059) (lf 30238650327059)) (node (lf 30239992635415) (lf 8855256902879259574312) (lf 30239992635415) (lf 30239992635415)) (node (lf 2056403) (lf 1130517866820010022) (lf 2056403) (lf 2056403)) (node (lf 16577798329) (lf 9003056057440805912656) (lf 16577798329) (lf 16577798329))) (node (node (lf 15033958556) (lf 1144026466477916236) (lf 15033958556) (lf 15033958556)) (node (lf 4362575925) (lf 8855256909476329340980) (lf 4362575925) (lf 4362575925)) (node (lf 1876069) (lf 1130538762238869612) (lf 1876069) (lf 1876069)) (lf 3162371))) (node (node (node (lf 4630814725) (lf 3490139) (lf 4630814725) (lf 4630814725)) (node (lf 128105521160329) (lf 117659421818926) (lf 128105521160329) (lf 128105521160329)) (node (lf 4899512329) (lf 1130494775330652172) (lf 4899512329) (lf 4899512329)) (node (lf 139104127639757) (lf 9076861010750892507148) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 918820095354028164) (lf 12885450816) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 11216124835161132335144) (lf 8855211860285916020764) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 15101206729) (lf 1130538756333289492) (lf 15101206729) (lf 15101206729)) (node (lf 16577896691) (lf 7674674287159932289060) (lf 16577896691) (lf 16577896691))) (node (node (lf 188437) (lf 94568939421740) (lf 188437) (lf 188437)) (node (lf 7010591510958326464662) (lf 8855446054063609479208) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980386013) (lf 1130517868027969592) (lf 16980386013) (lf 16980386013)) (lf 2056435)) (node (node (lf 99517413531813) (lf 1144037461594194016) (lf 99517413531813) (lf 99517413531813)) (node (lf 16980091061) (lf 9298059833138968330294) (lf 16980091061) (lf 16980091061)) (node (lf 15906676933) (lf 7674476113383164837896) (lf 15906676933) (lf 15906676933)) (lf 3195149))) (node (node (node (lf 1543626759) (lf 3342697) (lf 1543626759) (lf 1543626759)) (node (lf 1417261) (lf 112162400469046) (lf 1417261) (lf 1417261)) (node (lf 1044949476249731208) (lf 140747891376140) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 9298240007368015970476) (lf 8707601874500905631764) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 11745222791) (lf 17046683715) (lf 11745222791) (lf 11745222791)) (node (lf 31339638464533) (lf 7379481342685233922078) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135043605) (lf 1130533258909286422) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549875) (lf 1153055656032239652) (lf 16980549875) (lf 16980549875))) (node (node (lf 1286173) (lf 1144009973803499566) (lf 1286173) (lf 1286173)) (node (lf 4362543145) (lf 864785692092792876) (lf 4362543145) (lf 4362543145)) (node (lf 17114587351) (lf 1130531062973005892) (lf 17114587351) (lf 17114587351)) (lf 9335178535360133824700)) (node (node (lf 30239724216359) (lf 131951865233436) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953575599) (lf 9298239987019668127816) (lf 12953575599) (lf 12953575599)) (node (lf 15638257831) (lf 6789140484234552836104) (lf 15638257831) (lf 15638257831)) (lf 3490079))) (node (node (node (lf 9740205152082650513412) (lf 3252619) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8707709974640019669132) (lf 13422461000) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886871749) (lf 1130531059349127182) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203773485231) (lf 1153035863748902932) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5704491029) (lf 756694358199435294) (lf 5704491029) (lf 5704491029)) (node (lf 101716973625493) (lf 7895981175048344272936) (lf 101716973625493) (lf 101716973625493)) (node (lf 696393) (lf 1130517866685792292) (lf 696393) (lf 696393)) (node (lf 17114783927) (lf 1153051259327840312) (lf 17114783927) (lf 17114783927))) (node (node (lf 10551960982613777399822) (lf 1080963977066709046) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564861) (lf 7896026214343152943150) (lf 1564861) (lf 1564861)) (node (lf 876647) (lf 1130534362313244752) (lf 876647) (lf 876647)) (lf 17249067233)) (node (node (lf 8486322021408760414342) (lf 139648580960286) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 17248559289) (lf 1130485978969063432) (lf 17248559289) (lf 17248559289)) (node (lf 15638257833) (lf 8707745983091911983112) (lf 15638257833) (lf 15638257833)) (lf 3260715)))) (node (node (node (node (lf 1335443) (lf 3178821) (lf 1335443) (lf 1335443)) (node (lf 7046897705) (lf 11543412780) (lf 7046897705) (lf 7046897705)) (node (lf 1892553) (lf 1130538755527983112) (lf 1892553) (lf 1892553)) (node (lf 62129722712141) (lf 1153002877862707212) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 42334217805837) (lf 10469531676) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781505959233624260750) (lf 139652339056726) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1958031) (lf 882790749048438804) (lf 1958031) (lf 1958031)) (node (lf 141303419363561) (lf 1153035863883120662) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 118208171532435) (lf 92369916166184) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104730989123407855638) (lf 900812290088566824) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956932425629850) (lf 1130533259983028262) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17248886969) (lf 9076861048134287851600) (lf 17248886969) (lf 17248886969))) (node (node (lf 352291) (lf 131952334995540) (lf 352291) (lf 352291)) (node (lf 4094074925) (lf 900818887158333492) (lf 4094074925) (lf 4094074925)) (node (lf 7047258149) (lf 1108016360619688046) (lf 7047258149) (lf 7047258149)) (lf 3227907))) (node (node (node (lf 13221568645) (lf 3408225) (lf 13221568645) (lf 13221568645)) (node (lf 8560118005452542083208) (lf 100067638165556) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729796874249) (lf 1130511268005314572) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507057823949) (lf 1153011674090078222) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 918828892453707908) (lf 13690830883) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1466419) (lf 8855220867485170778140) (lf 1466419) (lf 1466419)) (node (lf 132505178579145) (lf 1130493676490096662) (lf 132505178579145) (lf 132505178579145)) (node (lf 16577880243) (lf 7674728330355460833316) (lf 16577880243) (lf 16577880243))) (node (node (lf 3825377289) (lf 1144008874291871788) (lf 3825377289) (lf 3825377289)) (node (lf 9076653869361651826838) (lf 7379481350381815316524) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980353181) (lf 1130533261190987832) (lf 16980353181) (lf 16980353181)) (lf 68727329366077)) (node (node (lf 125906229469349) (lf 86871887822876) (lf 125906229469349) (lf 125906229469349)) (node (lf 1564735) (lf 900825484228100160) (lf 1564735) (lf 1564735)) (node (lf 15369543845) (lf 5534689829625983565832) (lf 15369543845) (lf 15369543845)) (lf 3244303))) (node (node (node (lf 10134560903) (lf 3309933) (lf 10134560903) (lf 10134560903)) (node (lf 4094009381) (lf 131953610063926) (lf 4094009381) (lf 4094009381)) (node (lf 13758980235) (lf 1130485979371716622) (lf 13758980235) (lf 13758980235)) (node (lf 69826572574827) (lf 7231952420594004721684) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 3422740499) (lf 783715955829489692) (lf 3422740499) (lf 3422740499)) (node (lf 64324987297813) (lf 900806792530427934) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134423) (lf 1130537656955863062) (lf 14430134423) (lf 14430134423)) (node (lf 16443547829) (lf 9076861025044543668262) (lf 16443547829) (lf 16443547829))) (node (node (lf 85837127663780156267462668) (lf 98966985932852) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 106115288719529) (lf 8855337969871575646252) (lf 106115288719529) (lf 106115288719529)) (node (lf 17114587295) (lf 1130534361507938372) (lf 17114587295) (lf 17114587295)) (lf 115457101795695841518534718)) (node (node (lf 88859811084653856798556166) (lf 94568603549726) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12819292319) (lf 8855401037858544992332) (lf 12819292319) (lf 12819292319)) (node (lf 2023655) (lf 9076536749378697986056) (lf 2023655) (lf 2023655)) (lf 3227941))) (node (node (node (lf 109960357789828) (lf 3187075) (lf 109960357789828) (lf 109960357789828)) (node (lf 3154436111) (lf 138551887888456) (lf 3154436111) (lf 3154436111)) (node (lf 130306960629957) (lf 1130534357884059662) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040911023) (lf 9076897043945958047764) (lf 16040911023) (lf 16040911023))) (node (node (lf 99516339626117) (lf 819744752982736926) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702859460773) (lf 7379481348182792060968) (lf 134702859460773) (lf 134702859460773)) (node (lf 1007709) (lf 1130533259848810532) (lf 1007709) (lf 1007709)) (node (lf 140204310421719) (lf 8707800059272789360708) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 14966579351) (lf 105564055699520) (lf 14966579351) (lf 14966579351)) (node (lf 2056381) (lf 864786791604420654) (lf 2056381) (lf 2056381)) (node (lf 106994141370981130044981282) (lf 140754334384208) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 141304358772929)) (node (node (lf 31338833174565) (lf 100066832859176) (lf 31338833174565) (lf 31338833174565)) (node (lf 680003) (lf 1130494775062216712) (lf 680003) (lf 680003)) (node (lf 16175145161) (lf 8707800026287440527368) (lf 16175145161) (lf 16175145161)) (lf 3375413))))))
set_option maxRecDepth 524288 in
private def p32566 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x376422690b3089a3adc85a807ea17b06947c350bb807601fa85cd049019142de37e833ca16b00ec0a18e54a16304dc85850b3846e0212858ce55215f00ec03e50ad807201f2855c1df0576400680087e6a1530dec14a50a7807201fa84bc045212d42961b2818ca147116c2505019833a4062850c60b0c5d3cce3058f32a13f0bec043509d82c2063284dc445083142662d68045088a425e2418416a12b137428f50938aaa147a848c161008202da847c6ed0b291aee35d83949d9b3b347614849888a181a413c881109215fa0fbc1a503ed1e8e3d1882690eb21fc43a4ecd828a3b32846c01b0179422e763849f1c7940662e79018a113183c32a5087865607da842c3fb0056102a766cecd1d6d420e2d884189d9b1c7c76650818f8e1f4a83fc2530729402e8058820a0fb059c084507b8056417a7e9c5d71fa541e613f81dea0ef04ec7425075828a3ada839c161008202fa82ac1df20aa1fc2838c00d20df005c081506d82823952835c2fb020d41a62878484a0cf163c34150658b3217ba831c1610205418614081dea0bf0fec2d384d108153fee2238ffaa0bb1adc2dd8594a0b7127c763505989a6102a82bc04102c2407a820c31b2081415640988570bd50bae01480251c51024e020801b01260bac1ca417f82fe40da829c83b0f610cfe2ef806308550cf619e8381067d414601c902c9fd3066c7f45041833a4102827c03d209b018c041504b833a09fc0ef80c520931fac823c8770f7d4116008800d0255410e006812ca083172402d81e0861b1bd437b812e86130c341bc83089f0f01bc7c34f938ab619bc3b1413387ca3e4a097c133002e04ba32dc1a30086072a32bc0e30201160e32d85830cad40fe1bf83770ee21da281ec5bf03a540ee04880b483f30f7c1f181f8a0730f7419b503781c604b281ac5810b061a0a819c81310ad06c60cd802f04ce06c2818c0e3020d40be04880daa05b024405c502b81c602440105029834a409e2f081f89f2b0f5c7ca50258a6a106a811c31f112a202643e8808a04316fc20d501f812202da80ec155029e02da437c88110dd0bae1758100a037069c1268020a0330c4c0f0501780321652369c5a9036a1b4c80ac7e110e3219c438501386fa0e3c13750118092040a807c1a50bba1652806c81b0f551f7603b87dd201722043d6500990a61ff643b87fca00f17b4802c1df2007206c4274831907620c2800c87f0ff13ffe12582949ffb351c16b8cb29ff700fc20c4ff98b2a1cdc35e851e9fef066c7c081b49feb0e6c1f647418a4a1d02204c3fb08113fce285851d090d3fc60cd81b08e871cbc3a14fef80be01fa3a0c72f0e813fae39b8fea9fdb0fec2ce843108113fae35c851e9fd30b5c2cf803303653f9e2ce84350bdd02fe07181028177157c1f38768801f02ec00780be9fcb1cd42ab87090ecd3f8e0a683cb022205d27f0c5ff097e1aca7efc3a70c561d1a3aac73507b615443bf87670bb20ec429b875509fb183c08244738aa23f7a238c47109fa11ca7efc7350efe3f761ed87689fb714ec3aa410b88c21ce42ad86750ed20e0c30c41058e661d4c3aa86b70b6a1652043c1050022042a042c087001a02123cec04908291e6e005879d0f351f0e43e87c29fb30f943b54fd78b62104a7eac5b30452181a7e9c1a5065208b40fb4fd18d1a17142f84fcf8b3e06c27e6c6eb0aea17ba7d7c1950a720632004c00900023eba7e5c2cd07293f262248fc78baa10aa7e2c2c506713f060bd8fc101b53f0e02481069f83006c0964fad829e3eb27dfc0e302611dae39a876a9f7b068c02580209f77160420d84b108313ee62db847f083521ce125826e90c721fc43147a38f4621ca249c4910926137c28f4fb798fe31f428f4fb58b7e012c20b4fb39076209a7d8c17b0256006c06d47e591021f723d2c7a50fc9025e0aa80969f5f16742f78f7308153eb628f837f02d53eae29a845b0966121a7d4c1b900413e9e24b8fa29f4b197414d4fa3892a0a6a7d0c73503f217742f0876a9f3f17840fb4f9d834a07e27cdc0e302553e6606c829a9f2f03647cac24b05353e0e7c185629f271cd42ad86810ed13e460d285e303f13e3e41187b990ee1ee242ec87710b93e3629a84869f171ccc3aa4f89910220827c3c5e303ed3e1600480010b4618bc204885d10ee208a7c1c885107d3e06413883b0fc53dfe29d848c9efb0eb47b04f7b8c0a115a7bcc80310fa1f22799c57f1e66207a7bbc36b0c0a1ca23b2c7350ec93dd600480010b3a10242f78f73904222044284f71855628c27b7c60f0ca52226401887d11113db612582969ed71e9c4454f698132186c7b04f6787a62b6a7a7c3a51e9d3d9644788829ec7069c0d483949ec3092c13a4f5f8fce21fc40f4f5d9e8e29f27adc7330776193c3ab4f438e5e3d0a7accf4507d91fce40b87c7910e1f1a3ccc7990fe609227abc1b71eab0ecc1374f53873a0e645b04f51902e200644388009e9f14cc31387469e9b0b147a5c24b07660e527a4c14b0a66056a7a3c2b114353d1644288169e8714cc3a24f418b76106279fc7db103721fc3f347a98f52206a423c799108e15fa79ec0e30041221644388849e7720543e8c8910fa13ce644b87d790861f5a447c891111d3cde1bc83389e6b0ecc1384f3390fe211a798c88f112220523d3c7a70f993cbe30c838f0a3d) (ReplayFast.packedGroup 6 0x1d6e398875a90671cbc7a747458e5e1d123a3c72f0e8d1d76398875c903b10d46ec47d9903a1f623e7c81d0f9d204e42188408f83204c3e047b390261eca3d0c83b0f4120b6435882c900721f440147f7910e1fda3fac8870fe9203e448880e900f2244403482f90ce21e2415c877105d1e7e440879e8f6f22043db445990fe11623cbc87f0f2d15fe426857e9023212c2bf450190721402407c8330a011fde41a850088b320ac22c437590220dd23fac80f06e909263fb82488f3f1fd4124400b8f3e002a3cbc79700151e863d0800a83f306940fc4eb7834640f20d8c5a503613ab639a8f929d0b154481f4e558e663f6a71ec2191fd133de39a8fdc99eb175c7ea40ef82a603ba361c7370d8509560d382548ec71cd43b147678e6a1d9a3b4c7350ed107d60d281f483e706940f9416b829e05aa0e9c1a303a507460d181d0839b068c0e641cf8346073a0f8c1a503e1186639c86188ea71ccc3a947518e661d423a7c7330e9d0b460d482d08397068c0e5418382a2060a3abc7330ead20861d48f428fe301ac7cf47e78ab6437a3ddc5df21b1138e0358fd288170f847f240bb8e6a02ea13cc06f1f21078629d8f5a82ff11ec20b416587120e0c19c40c7812609e402f81e1220a3adc0b281431caa038c0d2803b0042022476184471d7e1674216841d21de40dc765816d02f6171c71e91010bde213c43f87bb018e3b0c049827903c2441475b81650286395402f841d21de3b2c2e3842d088e3afc2ce817f01c6069401d802108c644042f788511102208467a8cf70002417c2054165812609e48828eb70bc6069402f8cf519ee10ac26f84e30286395401d80e30042118c28f8165017d07867568ec304123b0c04987f1088e3afc2168ead0b9209e48368fe71caa213c071887f0fce3b0c2e4819d012609e402f841d20b604b40f0817b00b238f23f8cead0126441c75b90b51d8617243f8849f1d8e41dc75f84351fce41b44288e5511022084835800120091fc676185c9012609e402f8e3d0fe23afc21a906d218d1fc602c8e851d8617240ce827f0fe24152883c2791d863ab42e4809300be083403f803f00763afc72a8ec9886a41b22b9c5730cc93a160498ec30b3616747648e851d7d102e05f8ec902ca102a882c22b21d1440610f8ec2a1631adc385506b84f2038c049803b20d541662e4819d20b2078282dc093088e3afc216841d1d861724187809304f2017c098801101c6395487b906c8f7f0b4c0ab808684f31efc880427384e60dec13c4ec58a0e1282742c5bb1ff5215e33986ac8fe3024c76186931d8a16dc7fd47bf81261efc115806121623a123dfce851d5a04dc72a8ec300b608242e4819d20b638f413f81df0fe2204c42b87bf01263b0c2238fe71d7d416e049803b00c63b0c2e4807f085a111c75f859d20b541ae82f906aa0b7401c82d50f58d0e17a241bc50106ea43d441b47bf9d860824049805b00c617240ce87bea2071a342f551019d0a04f475b50ff807e111c0414dd9806a376287ec1610202006c05a50078412401a87dc60f0ca143e60b68194a1ef07ec03e506ba0d63b2284bc5b7212d3d361ee8f4c8f9b1f341ba90f590862042877c0e321dd43ce1698106a1e301841159026a1bb087c86e50ef866a04c2876c03b1fdd43ae22f848aa00b08240ce8fd105024012843c45b091541de049803f20eb017403f5007833a0a043469006a007400c2f6506d806a3f9c7b98dd8a0b3400c2f74f9f834a0cd47cf5027834a421a6ecc3fb0b3a416243dc4610ca1102e7f5851f01d61332179c3fb0815058e0b182f3010d1ec60ce81e085d701ac0d28335204d024e6ec8ec30442110483684d920ea024c87582eb1d5a172409d8e8500da139476587b10282395443d830f1f3605b40bd8e3d20963f36001807690f717240ce81e10fe2204c42b887b1f990bae8749076812741d46ec906d1d86110411085e519ee33d411e81a500de04ec74284e506523b2c7c885c704f6050472a80e31f3605b40be817b1c7a0144876807700460bac010816101260bcc32b50ed9d861ecc3d5881310fe215c3dd8fe7018a3afc04480490041435e0b08100a0db3b0c6ec8441044241d483690eb02763a148748ead0b92435c3f8881310ae050472a80e31fce17bc75f859b1d920bec7e150e9834a43a286bcec30b92067411081df21ce435a836d0751d8637642f2823d00de04ec74283291f7e41b2845c0d100411ec676182210f661ec4409883b10ae1fbc7e890e7211541d683a8dd8a0c3067483050eb80aa43ac0d28eac9f0f06941958f86a1d701540298ead1d0a43a61948f86a1cf172483c50e58b3a1714871c68d0bd9421e2f09086a1c3183c3a58650a06740cc3d950df8d023f6286ec6930bd942562709094a1b71fc42bf88131099127624e851ea1b301b4272842aa1af0a0484550d580921062869c16d02ae43461f4818c90b7220442d50cf8b4e135c36850cd90fe1eea432c87710c9432e13285a308de4282864d001057142ae0ce90aa9c5300ec04148698cca1fc440988688f7f09fc0ef87eb10ee1efc064808b1c51431e85d8e549c53429c71450c5807e01fa406c891101a0dd2761cec300da018c742813b1bb1430e2fe8594a1830ecc1855079833a081c83c50bf8a9e15ba85ac1fb01093b362d6860f0d321952761cec31d9a)) (q (ReplayFast.packedGroup 6 0x46642d88049232e105c768846504c2029243fc42d23322204705917d1cfa01048cb8ed110fe3c2c21e85b1232521fe8be8e7d0b5606cc7f882d304ae21fa8ccc8811c16008c01480271da239f48cbc2330b66465617b81d0a32705fc78f51918b9a20e28c4c2d92311463e44081451c154636232918b8b5610228c4c5a90365461e16b8b0ca30b16ac7cf518388ba18628c0c2c5067545fe8be8e7ca2eb01dc80681dea2df45bc8ba8f251102382c103821d04263b7c77a8ed109c6011c8b6d16d1d4545f644081411c1545ee4408e0b09c645e60a28ef4a2ef22047058139026a3bd417b8e7ca2eb22041108e0aa2e7111420b51718bc607d28b7c8811c1645bc1098ed0a2df220470591711dea45bc1038edea2e3220410e8e0aa2df07ec4408e0b04423c942d984e303a23a8c17b916d826a39f28b5c061215945a623d8414a2cf20ac2565165894611ac2448af2a2c710247b985eca2b701648ad5161805e09847f8515fa0f238da8aec05b06221ec28adc08b1d7d456603090baa2af16f40e85155858a0f7419d5009857240242f951518a06139a8a1c3b31ec145062d981cea2731f9442885eca26f00dc2d5902b05ae44c641487a5036544be1309144a057134c1794881910200fc01e803b00723c2c7688e7d1c6e09cc2698261143d2206440912f1c8a40ac0fd90dca057017c8158edf1fde10b4223844d08963c2c7928f1f0b3a172434b85ed1f26214471b8f89012244d440e8ed11cfa068c79e502b80be01fc0d2805f085a111c226844b1e163c9478f86970be621447c4881d1e8639f48158e36a25f220402f80c11fde10b4223844d08963c2c7928f1f0b3a44c434b8edf220a3bd410f85f310a23e243f2881d1cfa038c03e8227225d44ce02c827f0b9242aa893c6970d1a44e478f4881910238dc01c8063224e3c94226807ea24f018c89388811c6e00e48998edf00fe44c62169130a267018c75188811c6e00e48a8807ca24f220471b803900ba01f44408e371d4607ec89b8ed12282450c76f822b045e3c940d2842d0122017401c844722663c2c89a85c51e4e44ac1499126a28710b489b8ed103f6111c2268f0b1e4a44cc2e49134a283220471b805d214d44de118913691033a8c4408e452282450a8a9c03d00fd450e02e9142a29300f413951458b563fc47c082f2a2832204722805d01324504223844d08963c2c7928f1f09121a5c2358a89140a1ab410488911dbd45060fd842d1d46454476f813d1dea08c411b8ed11e4a00bc130859f0b9220d43f288510bda112c34b8f1e91033a8c0459145229205b48a08063215e07ec4408edf22a308ac89b4881910217242268f24a2834504751514f8bae16cc8a6c1f703ea07447a681cea29345140458ea300ae45228a5c5bf03a1452604c8447089a112c7858f251e3e12241fd803108d63d0c45f89eb103e043c3cb5147854628da8a2cea300c6450e03f803b228304dc73e513f870609d289ec5bf039d44ee2268084a263111c2259130a27312547935137827a3bd258ac343067a0c4458a5135806e167c2f688511f121f942048ff108ca095c828513388963c7c345849f1e4d44c678f8f0b041242d4722512f9da243ce01b90f3036542d62e490b4a25b0ca413c91292179123e2e4820f03bd12262448507091d44ae14985dd1f3922461498890a253079406c812e9f273e4c7a151278042036c165912587be0cea891c70b09961afc077512185a6021a88fc6d70b2944761ea83f8a23716dc88cc4830835445e2f081f4a22b094c2ca51138a1a145425051119ee617ca887c2830cc944362c48650a2173d0c2358fc0a2132074883cf730bd13e3e2d1808b006209940528f8f081144062e482091d7d43f6031807ca1df11a47f64fc19f8212b2873c45b0909437e2b0818e8903120420d50dd80be01f286cc5370e9d432e2cc86910bd1431e2db841aa17313d454750b58b3a1a5c2f6884f10363d6a83cc161010d41de35e84cca0db14d424250598b3a4162835c59b0bdd3d0e0188f42a0b71a5c2f9505587f20de419b504b8d0a12b2824c5a705e51ef63de80c8a07f167443e503d8aba0f7c0c1502184fe077a005c00b0191401e01f90058b62105a75fc27f1d7d3fa611d80849fcb42e40ed4fdf807e3f76031807e9fb7134c7c84fd5859603ba6eccdd91d7208247554fd38ae21022005d04700153f3e22d84869f8320ac41145f38be615c42f84fb18b6e421a7d0c0631f8d117e22f80969f3f11ac2044f939ee63d3a7c8cf4f0b3a00d44288f8905e53d6e02c827f0b92077a7a7c59d0bd93b3e34b868f1d9d3d0e2358fec9e5f1cac35b87289d9700b4269846b080d3b1e2cd85f29d8716dc20b4ebf819241240ef4dd9843e081475748918bba07d2443c5e30855220602c904a8da7066c369487f808243f243ec5c9200d21e62cc90dc90ef1724802486b80964082433c0651f6121360328fc0909706947d048438e723cba420c05121cd20ee34490ca9073015483c483583363f3a3aac72f1fbd11ce3aa847282b7052c0ad4173829a05ca0bbc14d02ed1d263978748836b066c0da41af833606ba0d9c19b036505760a5815c82bf052c0af415982960562202c3fb0809101e1fd8406881b0fec2064175829a05d20f1c19d03c5076e0ce81da83bf06740ef41dd833a07723afc7310ebd) (ReplayFast.packedGroup 6 0x382c72280510f7e3c2c01580770f56206c2f88edf2042028c7a088811c16391402887bf1e1600ac03b87ad0fca45fc2f88edf0ae21724792915f21e63b42051cef51d463d044408e0b1c8a01443df8f0b005601dc3d687b722fe055c0b08e370116028c2358f1f092a000a751cf411102382c72280510f7e3c2c01580770f5a1f948bf8ea3008e3b442d5912103653a8e4408e0b22fe04e405f8ea29e831efc78580031102382c21991689e53022c0ed887f818a1e6e08b879a8f7f45fc02487bf041745fc2f88edf1102382c100820b041e3b4477a91971e491efe3df8e371e823c948be8f1f10fe3ca27a0c8811c161104794cf290f7e38dc8bf80491102382c722805100ee04ec0a280291d463bd48cd8ed09e5317c476f88811c1639143d5881b2136210479247bfa1363c948bf804922da3d04794859b0be23b7c4408e0b041e3914045802500a2000c20c84150b7e119476887bf0f5a45bc03b47bf9102382c01287b70fca028c3df81b2a2db10b42f88edf1102382c722909b1e4a17241078f270f56206c41c509ba2fe16c4024909aa057009c21b902aa29b010c0e745f18be23c948c78ef509c645328afc047232d453675188810276382a893c43700ed43ce8b081b31c6e0b4c83c507d8b5643ca817c22903a139f6020907c9b2f16fc025914c8be3449c4408e0b000617746cb8e7d205e3cb42f8502f9102382c6cb916c9e5b01ac19481f69b2f40bc89388811c16088472280030bba01446cb8d951e5a01ac07181f503ee0a44146832f072a457c76880290b3e46b403b87ad0fca43cc0d98f0b05a63f0a8afc04705fa072c1dc86569e5b40bc89388811c1639140288ea31e5a45dc8af8023005200ac768914b1e15457e4408e0b1c8a01448178ea31e5a45dc11080770f5a1f948c98ed1234a457a8c9d02f1102382c7228051224e3a8c79691770006177402381cb010e041c1dc801703ea05847b051779e52166c4408e0b04420b4c8d787ad0fca464c0d99176a32722048c98e0aa35f22047058077232700a48bbd1771da13cb675188811c163cb417d91929e5b391489391ab1da246b47968106a35b220470582210082012471b8f0b234a10e43f190531e4d46ae02385bd06020742796d1270006177400b80e503ea07dc148833b0e363cb2893c003092a40bc4408e0b1c8a014411091271e1600ac03b905310aa416c78f51a994fa107454d51279102382c7228051224d45e60228414a24f40bc4408e0b044245e403b905310aa449c2f95179a05e22047058221005200947688e370b7e467478f8697234245e28d3c5bb083545e60fd88811c1601dc014814522f23b428d2c59f22c1468e13089f8a343414c42a85f2a33f1fd440b83ec8c2f1ff415c42558c2e09528c9c1391de945be21f9169892a3c7a871c59f0b8a1a3489c91609e4f009402880768be304fc77a432780aa40ea001d1930006414c42a90e31e4e0c9c79285c522de17c20bdc22521d1000e8b48ea31102382c001804f00aa014476f8e4502f622047058141028a39f477a83291f35000e87188811c16000c71b802522de01da8b4d0e31102382c0018e37004a45bc029807720a621548718f27064e3c942e2916f232617c2894c5bf00961062871c3271e4a40be44084411c15000e1938f251102382c001842d087e10e478f8f0b008a45a2240c4650811000e1938f2509023b442cf8f270b8a45bc817800320a62154871502f9102382c027805300aa01447518edf1c8a0c9c792916f1e4e05ec81784970d5a1a345068a7d083a44a2001c00322de220403b8e0a890312048bf5179844a3bd2240c8811c16010c0d184811c8a01a4048802101c63a8c029800322de01dc3d7882b01ce0c9c7928f271b2e365424b849b1e3e05a434584ad08ca407a240c0430006220470580511e4e0c9c79285c522de1a3414180770f5e414c3fe885505723d3c2f682571e16166c75b83011e51000e4408e0b1b2e36540008023000600a401580271da23c2c73e85bf233a12047228f27064e3c9478f868b0b8a45bc4408e0b0d5a3afc5068edf044a45e2240c5bf012201a47de80e70902126a8cec44302fd466e0b080e323330bdc0805193864e3c943468f26a2fb16c4227817ea2f701247a0417f808a05fa193c8811c160c9c02980551d4645ec76f4327864e45fa8a7c261057112762d49160864f0c9c24b8f1f1102382c43f849d004600a40158ed11e1616cc84d487f910210f4705449d9e4e0c9c24b8f1f0d1e01a48b788811c1601dc3d687ab0f5e3e2440d87fd105640ec76f81a510fe38dc0488041093a00840718ea290ff21fc02380491da24614785487f90fe12b2830c229229d21fe232846b1e1616c48b9449d821a3c9c8b7903b1dbe069419384971e3e1a3c03485d50122010443f8f9d03ea008411482cb045a058419d8377070609c425684650179126e24d849ca0771734830487f80823c9c19384971e3e1a3c8b7827b0572095c3dac16120750c9e79388811c1639140288283231e3bd43da881b219a464476f85d7045a0324044808b1c6e01bc85e81f5064e0a6c125887f02c2010405a487f9c8a463c77a88811c163c9c3da881b23223b7c271916c8f6b463c77a91991102382c028916f0f561ed43ed807710fe38dc045917f10fe38dc21688811c1645f421b8f0aa2fb))) (q (q (ReplayFast.packedGroup 6 0x48c4922819b242e4874011837d071e09d40a78049246a328c2f181f524822adc04d893b085a11148718d6c927724ec0a78ab716be03cc03987a0a483328c356822d027e34d291ac15502a2036c1f4814f02a2064c2b68c88a46305540a880db18c90c9e15b837d071e09d490e92130186485c0118c3117d216941098ff10fb6206c9189235064e30d291ac6891862169401182131fe21f944289235188a08b491bc145187148d62e284410bd948c61be838f04ea05540a8923115d50ade1be838f04ea487490980c3242e48dc61882b703f608540fe8c45246a30d215bc5a50d12008c0a781511fe21f7c3fe921f184a0a0c86882b6a46f142c28e921d007e12341be838f04ea484c0618689242e05540a89237248206c43ef885d0ffa20ec921924581b631b2921c2830571490601f815502a233c42378b410506036c6305237807e48dc91d8cf0a46f07ec01f821503fa28742378d55246a3442061d2170a3a142c6268d010186490460a803f091a35742378af3042a07f491b52418186084c4fc523f88de2bca061c5a5189a07ec0d887df0fc61ee47d980c3007e012460a8141195d48e62368a1c81873134011851d029e142c0a8848d1aba11bc5a08ab5159e102420680c3182a00ec07b8cae81871474289850b0a3210cc0528d750186125c7db5213a43a0df41c782750a3a054c0a7850b02aa3ef401e8047091a484c6ae8c4d182a32bc2378265156a48e40de923d81ea2d2291ccaf3040e088491bcd211b0a48d62eb81f4a427142c28e815502a63ef4246921d007a0df41c782750c161a2491b923917d248d461a81f50b86175c6228221242548d61039234a473099491c923b88de287291cc265180a48e468881f50bae355411089f8a4730a041038aeaa46f1a24023803d02aa054c7de802303f606f491b82652472301464f923b1a22400614085cd00aa0ae480081dea47705540a98fbd044a04fc698523984ca053c23785a310762d0455a8b4910be0a047d98409081a03ec64a8bf1045210e4653523783f61a24305803d17d248d461a8229188a171490952358502173402a886990d2077a90ed22d243a0df41c7827502a60e140aa923524360a5a91ad2172432487c0a98155243648ba918c28301b6309290bd231242e3122918c26104ca33f2917d22f050609fc690522f8a3a144c285851918ca0a047db521f82aa054406d521da45a0e141be838f04ea487424f8295243e054c0aa9231245e0082919cd1104fe31b2918cc35184a30c413f8263243148be1be838f04ea487c13288a8a45b054c0aa9228a457403403b522983460082913c3c507d94896912846d08d230f2912cc4108de3542911d22303fa084c5fe522399d2081c5fc5221a44208541048ce8a44333e40fe8d18a43f0df41c7827502a605540108c49034633f413088a8a43b054c0aa921b834a008289cc215227220d290cc15302aa24ac010521784c630c290ac03d0041484e0aa81531f7a30f401e804717d2309c21c8f9109ae31442de813f187208940e64d978bc601bc6cb41cd85f20732908c09f02b918ce319863f0b291d563c08754a41f156437e812709cd481e3c083bd0a7e47fc7c586d7240d20661e0831d07da202440c46158e72185428f520d834e069414a4125823e0494010520b860247e2904c2510535481e31e86310b2948162dd917b0832480e057816a8a1f145428784e6a40312d485150898d3a42228ffc3bd0ea547f629f8754a3f7163c37051f98b7a074a8fbc681053147d61f2829d8dea155c3b34299853a0e0c14c51f38eea1bd475651f180d210aa8f7c1e5067919c63bd867123d147b6371833882cb059414b51eb8aa21ddc8f4c3e50ed1477629b91dca3cf17840f951e5899203ba8f1c7bb110e0ce28f0c3d30a961d72231c463012d477e2dc81cea32f03c48cb51cd874a057c36587cf111a47328eec78b1f15419e2c59066a3b714bc3a351d984b20b828ebc32900d63e6a072c6bf01c93e960608fa4a3ab16e40e651d38dee1d9a8e8c7310e5e2f628e7c5bd0b721d5a8e6c62b0a5e1d223aac3bd1f150dce297875485c70dcc12c82e2a3971b2c8da51c98c02090a8e3c783238b1b743a946358c8218d42ca51c3878e1d6a8e0c3a30d961d128bfc3bb22fd46fe330875ca37b0b1418351bb8b6e10628dcc3bb0f0646de29b8752a36b0e8c4448744a36720243ea517f8a6e45fa8d8c5dd03e546be2ec8104a2ff1e1c8bf51ad84de16e40e8519b836e0c128cbc6c5060d464e0788308a31f019c010517f8c8a3e2a8bbc06d1f3545be1e883d315ad45b61e9875b22d33ce40bb512b8132186c13a512181ea056a444c88905c943ce1c48270905b0e0c1384471813e11c23e5c6e90eb514a616a880c88e3100c0af87cb08e1057e1cf8529013e03ec0af47cb905a1f2a84dc5bd03994126137824f0ca1072e02381ca9f430434371833a9e83079414a4f3d8b660732792c5ab22c13c7e1088ed09e1716cc01e81ce9deb08448b04edf889a3e82424c5b110913b4601b91891f02417a751c0651e7939163ee91609c6f15c40ef40e581ca0b4212ac2550729382e033912a814700a43ee91a48007028c24f8002912317242cf88818d2e17b23dfc5510ecd17c626b90488417019c44840a39102382c2f88edf22fe028c100820b008e3b42051cf411102) (ReplayFast.packedGroup 6 0xa0c6488403168522ae285851d091a11ac45591649a1307ec10a913b1b012186269914480e7001c90e8b491ab2008c624807319fa011c4304cb5892a363a061c13f1a7901ce1098f250fc63ecc82987db219a01cc7939185018631e2039c43300e635c424a84971b1e31e45a5c08b050603225a4c03f00923044430c1411955030e24b8d70800f48741be838f04ea147428580c3000e21841328b4b007e123465a844b169132d6285803f0a3a1234430803f04ca12549128b5b09ee2d925a5c37d071e09d490e80c3000e218424a8b4a9923022c0524b4b84ca0df41c782750a3a142c245923918112d269128a1c956b053c55a80f716c922ae0a78ab5007600f41be838b046e0c0c91e486180462fa401f803d007630f490b8c3111563114430871918ad21866138c31187a0df41c588609157085441a87e31f6643bc0d8c4951881001e0618007243a008c0a98155092a310434a81b11f7a30f491285a308660af67e084088363001c6208695243a008c0a78151242e30c42d2821303621f7c3fe90d1057906c690b8ff11861001e0618495000d03ce23784390811001e0038265018648741be838f04ea1474285848b169211b49128d6d00960884063819b234a1f6c24f8c7100a203ca003c0c3243a06c45a5851d0a16122c10985a522c21f7c3dc87db03360994011837d071e09d400380f38046053c50e89c3115611b4912809b00921e5c0798ca2800f001c02880a508da1eba5a5c49501852d26132837d071e09d428e850b091628723d7c49f18e106c6132921d06fa0e3c13a851d02a6142c0aa81b10f5e2d2c7de8047037a08cc2468b4908de34c409f8c9e9693053c55a8b4901ea327c302843716b52d2e0388239156f1c7c68448598812210e80580768f5f06c4132807106fa0e3c13a87af244627e23d7c265018648741be838f04ea14740a9850b02aa3ef402385b31e7a12343d78843039a1d5c42c82071a223254692846f09ae2d9242ccaf315f6489431286a115f1210e1328d0d1a62081c91f47af84ca0df41c58343043a0c1c579871908de35a20d8c145036208a41168cec8363030c2e8921d06fa0e3c13a815302aa082c0fa81f70f5e3ef479e81b10cd233d41ae842d18d234c42378f8e8f5f33b4271813b197906c61be838b008e16cc79e900f03621b6418341b1871614648138ab681874874009837d071e09d428e8513070a142c28c884301860a5c0d881fb0f5e084c110821d10b20e2c28c8c31188a30e42d985d7204e2d2a42cc50b0a3a48741c7838501860a5c0d887af04262164246829b06fa09d490982651439217e42f8fb308112d2e2ca8ab7839a1b0a42cc04b156d1ebe0d881fb071e0e1406182970a16144c28e851910864874009838b0f5e21642008f85042a08446068c010bae16c481385950e3a1b0a42cc7af17d209941be838f04ea1474285848d247630123d7d21d007a485c01f837d071e09d41c280c3052e06c43d785130a3221647c282150422355469890f109c6359466484e709b6288242cc38f070a030c90e803d242e142c28e803f091a00ec0d8829704f6008c1be827510b248ec61848598d1207ec1be838b042a084442c846f188a309c61c871d10c3314418584d705be2d2a42cc5a30c16053c55a862f10b2217c43088631f661e94332840d036a170c2e580fb03ee32641958cb48f5f3054648803b042a08446578d851a82138c09b8cd883630e3c061827b243a0df413a87af0361324660a803d1a0106c60118c910d1206c45f4803f007a30f490b8c310b460ae47f892358fca1fea0d8c68904ca0ae43fd885b0fca20ec0d88f859f0a012c01f8bf89f0b301401e8cf0992314742858c4d182a099401f848d247635723d7c38f070a030c14b829b04f6487401187af242e32442d28ff10fbe1ff415c86890d2a491a3d7c38f070a030c14b829b243a0df413a851d02a6142c0aa8fbd091a011c0aa81531f7a09ec01181511f0a48d434487af248a099415c87fb10b620ec64f8135027e492e6648d3124930ca482247af8d1205540a98fbd00ee1eb43d78f890ffa0ae41328c3d184e168c815523584f631346ae826508de2bcc1148d850d2610e48044f8582aa054c7de923502aa054c7de924900a63e140bd814524953e16344860b185a3e14664524b8d12182c61c8d311f0b09942378f84a493014c6578cd9027e05ec6a05235800e491491a8d5d0866491e24b8d74a48b30f42198497188148d6344826505721fec3db80a52427125c9124c91a42e30c4680868905721fec42d883b19e22ade024893b99220c9e0a98151027e04d46768cbd056f0ca409540c3a43a0df41c782752426485c0618689056e24ec5fc8ab7064e40046744327a4260adc49d8ab7064e2fe41be838f04ea4874061921713f2178c7ce9235045a49060a28ceca46b008c5fc824319f20ca465e8053246a01dc21c813519e2012464852358b321a2430587ad0f5e216c3fe862f248611b46308497018d48c68198076956f2fe40fd9223044207d42eb8cf892770adc909893b03f6488c109821503ea175c606493b864e0adc1be838f04ea487490980c30d12485c0aa815103621f7c3fe92431276036c5f6493b864e0df41c78275243a484c061860b242e1a242d281b10fbe2174317846d0ffa490c41d87e302aa054415c82bd0502)) (q (ReplayFast.packedGroup 6 0x22ae9248cd0813717541c7837d013609bc00386a70b5a068c0a98155089200840dc860688e300940158c3c8137026c0a781510966063a15ac2b5058628641528a6e85870a8c1558a24856b284c1618a388137001c353837d0a16160c04d87530e3e0ad2161c2b1145d0ad600386a70b06142c1be809b0ea605540a985ad0caa16440108acb092a128c30d838f029e0e141c588ab056a0b0c0de829708921c4c3c28497067248bc5bd8abb16722d1455f8b71171e11c45c84abb967a2df45b68b7f08e22aea59cc2b116822cec59c8b43068a100c6984b7b967e2e1c1588b7a91570df41c5809b060a001c565815502a61a9c2d686550b220084455804c8137001c353858306fa053c1c281510e96026c38e83f91f1d2f8e109821d19d92dbe1fc81908137001c35385830e9605540a985ad0caa164401080230b122b2c0a7860703f61c3c36e809b056a021c0264b039eba299204dc0071596026c24a838f070a05540a8829701b62dbc6cf8d2118fa173c5814b6f9a5a17346448b0380a220e458187ef0116414c8938c3c9607014475f4acb8b5a11e422784128137125400385ad0d4e2fa404d86530b1205540a9859100422b2c57bc71918412b2e60a838f070a2b2c24b8bed05360a0c60c837d071607d4114822d17f23004182826105b22ce2565cc051832169c60a838f070a2ff414b8281243e2fb402c8acb17fa2fe491191611e7e40ea565cc19180a011c5f884d71469026e6028c150d4e16b41c7838501360ad45fe829705022b2c11981cd22be30645f884d716862e441578b0295970ad45fe828118421d2c60081a3180a306416186d3008e06f45f887b989ae0b6c5b746d382a6055401042c386fa0e2c79e922d008e0c1a15ac37d0716175c1148f3d245a07dc36e804706ba0c1a04dc6a70b5a0df42858bf90f72119432a860901360ad41088da2856b2fe42ea87b904c21cec018837d07160b0c6008c210e960ad460c830505b21b4c2018449168d0b0e2898519045a409c7968c1d17ea139c26d8af6856b1d2c60c86b50e26307204dcbf90b5609840cd83fb182a2f8c1c78149029e0e140a88bfd052e488c14085cd1e4a2b2c5758ab10fb61f7c11c809b1036211c3fe8343056a1e640ee82c3078a0e6c8cf4ef59e7e077a3dcc5ab06fa142c3dc8ef51b473004648c71f0e3a1d4a3dcc26100621f7c3dc8c911b45475e0148025186146961098f24a1c3127c63a4d79808e482a0d8cd79092a06c284fc465082542268448439087e3542844cc09086230126bccd79036306c4220843b181135e60d884411af22fa460a8bf90d1a098410a91a50fbe1ff49218da3892e2fb26bcc1b1071e0e142208be9182a1a3424b8bed05360a0c6bc81fb041245c45fe4d79947205540a981a30042053c25a89fb138a28cc0dc809f142533762c786588f5f08842f942b7842a46920d8c15302aa33740d88be9180a3ef45fc8215234a438c3f28c1510a205540a98fbd17f208546d141b1844206c461e82b70be63f4434b8d5d0caf12546a842b7804a088442888550fca414c8d2807719e2051409d80551a6233240bd8d1083630884003838f02a60df40a781551f7a09bc15b8c310b3e00a40d888510fca06cc169813b028230b461380490cad06c62f98fd10d2e06c462642b78f5e05540a98fbd0b6e088415b905310aa17cc7e886971a02031c23c9088856f00940a9815100ee051409d805519da32f415b8ce88f5f08848d290e30fc61f9482988510f5e17ca66ec00721c2088466e87ad20a63e2442a85f31af23f9a66ed0e1044248ec66e8f8910a217cc87287af8d2e427c6208d751e4e1eba84fc495092e31347938c7c99bb08840158401103a417c66e8c391e4e3d0c63484971a69337603b8cdd00aa053c692909f1929337609d815302aa06948eb822519ba01340104cdd829e054466e51d7829e054409d923d19bb475c04382fb19b948f68748c8ca1c348ec2ce8be9180200c491e81fb042a08245fc8bfd21c2207482f8bf123563062870d027183a171c7c488510bd21a3434b90e0a47b48f42e185c70b9230745fe832b204e3e74112827b17f209848d290090fc63ecc6bc523d806216740a9814f0bde3b244288bf11f121f9482f8f2518322fe417d8047021148ee2ce8153029e087c91d85ef1d9221447c487e5028a2fa45f880311e4a417c5fc8c19008e0c04084523b843e171491e8851247605146d1c5f30d2e368a91ec5c9043e054c0aa8f890fca20740a28be917fa2fc479281a517f2011c010523b828a30526bcc5c90b8e17142ce86850d2e35e4870cc151b4712546044d79805641ec20484651b46366c24a8d789b4716d46d18d9f21c236aa6d1c5b50d6e1c346d18d2d244b183c807521d8b6e459290bc5c70bdd484e0a9814f0205459623c84169f1f12dc0c94d3d88a61062684c4d316552d261898b0a9157053c04348619fee1022039c46b1439001e003837d071e09d490e8b491ab201cc608803d007632ac90b850b0a3a12346248861092a35c42358ab490c3001c90e8073182200ec655803d19fa485c5a48d591892008c6c78d091e4a21843ef87fd11563604218868d1ae2490c24b8c789157001c90e8073182200f467e837d071e09d45a48d591892342479287df0f72008c90b803b1956363c4308385115635c424b8fa718f2) (ReplayFast.packedGroup 6 0x142c28c81af090e026c11690e9204e139c7e38467095e04ec66644af885a12bc6ae8d6519921a3c26d91a90d4a35a2257c5130a32139c257813b19c112be21684af08d63134616868f09b646a43528c56895f2a1426d8cd90d1e17fc54444678a261464273851d0a16121c5f48c09180a2fd460e846b09b62a1204dc1af009a026c2578149886e10f46a8409b800e026c0a486a5028a35320a4c04d06fa0e140a483f90a16144c2b7814f02a206420a4c09b246e026c0268149028a34d20a4c04d0136052428e850b035e121c49d846b08ce1a3c0a28d4088cf181438c8b2d043a2f6c2688d4481371474026850b035e121c0038be918123054602868f08d6026c544417984de160a0a4c51d009a142c0d78487000e05245f48c09182a3014347846b01362f3a0a4c04d0a260544017800706fa053c1c2850b029233d4352856f16dd052602685130a3a12840608151005e142c0d7848702a60e3c0a4837d029e0e141378be3140615cc08687bb0ed648dc09581e5248209845598acd16b62d8c298873122de152c0bc893b08ce1f4c55f84cf0fed24ee0a28d308ae7286c2b987fb985a04e461c457384c215ca3fcc54b22d915ce6768139197906be003815502a600bc0d28021009a0e3c1be838b1f7a1114024826f110e06bc2b987f906061fec558826112752ac60a78ab3168e03d441cc14519311fee613813f18711fe62898519045a43a438b84e68ae70134003802f06fa0e3c0aa81531f7a09bc0d7815502a606940108049087a050465141af82aa054c0d2802100923ef420085e317d2302460a8f850d1e09840d7809b109106be5f8837d071608b4600830305ae2d3c04dc6a5184100be026815302aa06bc5f48c0917fa2ac441c809b182a0a042e6868f095e3ef45fc802f04c20ae43fd87f90fca218c2b98ff0895f30242178c04813720e4216804d0136175459e84af1fe520e6558804d035e30245f4809b000e16b428e81530a160554580860f0d3220e40d18fbd0042121c60280470caa11ac5f881b91a1120e6003809b16021a64307804d0b5a14741c7837d0a1609bc41c84870ca92c0655881af17fa01346048be901360e3c0a9837d070a055414b8c1505021a3c5808fbd088a09bc5fc8261167d2c066048be90a3a142c2438c0508d62c045c18603171d2ac60d78bfd009a30245f4809b0baa001c28e838f02a60e142858155040a488c60081a31f7a457c2438c0517e211ac2698609052e30541408b8a8c1316b41c585190c1e165438e87170d8506be04d81af040e08749118d0d22be2d120d7c04d0136175400385ad0a3a0e3c1be850b035e30d402a86091562121c2388c3d00ee1eb43d58f89103640ec626860f0d321954328826f0346417c2ca86d718a12ac630481af186a01540a981551f7a12bc8eb8c4d00ee403481d4609835e013421e8c40835f013458181af087a34520d7c04d1606026c2ea8609095e001c2d681af087a35d2257c37d071e05540a98fbd04de026c2ea8007070a1a6424f8849052a08e41b582b4835f01541be838f02aa054c7de826f085a0094026814f070a054432e82810b9a40ec14b87e90fd61f9441581af0d1e42ac1f481910ac2427c25741af82aa054c7de814f018e09840d78ab1243203d40248ca28c1310b402680070a3a142c2438b3d16962db402a828120761fa43f587e50ffa18244328433234a031a432cd5119e21a3c8a7460980aa40ec3f588650b9a0a040a9814f0a26142c0aa81510346008430486850d4a42ac1f4856f0321182621685ad0c0e06e432a86090cca1a3c21b8d5096db34542198d10969735d42198d5c967b001c2d6838f02a60df40aa860f0d321954303826f037248a2581c04d0136175400385ad0a3a0e3c1be850b071614645818487167a183c34c86550ca209bc0d185950dae1b0c3898752967b00940a98155167a068c01080471696015403b87ad0f563e2440d903b1aea35747658cae96972cf40aa8153034600840238b458282325259ec025167a34546888ce91e4a2d067c09184967b009402a80770f5a1eac3f2881b207634047928d5c9607013404d8007071e054c1be81551f7a111413788391606015459e4b0382aa054c7de8b03167b34546908ce90d1e09845af86a51a592c0e01280770f56206c0aa81531f7a40ec68082611c8a2bc42d482390e3a366a41cc4450baa1a64424823906d62c0a04dc04d03620e3c0a9837d02aa31146068d6d1a32081c04d8d551f7a09bc67c823d2345026e04d8d8500aa081c012846b086601dc3d687ab1f12206c20485711072438204dc055040e00940a981550d1e0a0481d87eb0fde1ff482982b900ee09842198cf91f7a3552026c1b1092a026c6228d85181a01345a08d19040e015481d87eb208e2cf25a0cd8502a605540d280210092011c6aa8cf904263c943ed90cd167b2cf424b8c74967b01445a5404d8362026c62284951b0a0e3c0a9837d070a055424b829b18ea0a0c0268fbd04de33e4565c261142501360d8809b181a0e3c24a8385092e0a6c5658c4518ea3614653815302aa2cf45a08d19034a00840268225168704fc69c4b418116014459c4b3d8362026c606838f092a0e1424b829b1596311463a808b1b0a01448b88d191673173475f4acb83f6081c8b88d18957f0094109912e9577054c0a780472331)))) (q (q (q (ReplayFast.packedGroup 6 0x2ae6017869b0d32053c0a890d10d0a053c4e0800d02a6280455c89fd020203d462d8ca7226601bc64a4ab986fa0e1455ac36707f12ace13f8aea928b087468647a18032174430446d38502432481d409d805e02740348bec821f095c85281d2813b2fa4017804f011601bc5fe809d2202303204ec02f00de01b41c280c1071e0a545fe827f013a2acc5fa8be9001a0df43d086d3021e25141374ab397ea2ff41c2838b18020cdc102831115f925168af813717e1043e8a0810e8f430274017806f17fa09fc1c280c1071e0a545f4800d06fa09d4608914104ca043e9118aea813b027455981fb005e01bc5fe827f00da2fd41c280c1071e0a545f4808b009e0df40878c0104661c5c1b1826f183a0c6c59d410f84fe2fd41888fe4813b2acc0fd802f00de2ff413f819d00da2fd41c280c1071e0a545f4808b009e053c1c5815104c22fe41198c01066e0c444a28ad51572076c04e87ef021e1e82559c1fb005e01bc5fe8be90116013c60685c91d7d21967da847904e91b4e12b86d28ed716b430346d384c2477c5fc44af82a6053c01391d72332309a039c0370b562ad4792402f80e60df4017814f070a05440c6818f0ada119e1b583f888a3161c01041af80b23afa03dc5b7007e11448b2402f805e01cc0a78151031e12dc0424073805e001c233876b00e601ec6b6822f035d01ee0178467034a054c0aa921500e63104233807b005e06945a08d510a3a142c243838f06fa053c1378ab3018e08542578af315962bc42018af480f700bc23381a500e60e3c0a9837d02aa08ac113826f156600840638d3506fa0e2c01d8ca306060b5c50a40738a3a142c0178467034a2d04243838f02a60df40a7838b02aa1b4c432822f0456089c1378021007601ec1818acd00e610c45588c9f15f3270c07a8a1480e7355467c826100e52ad67c0840890cb219434b800708ce1474285802f034a2d04243876b0bba06bc0fa86d3071e054c1be8155004200f41378ab5221600f40a78ab1167a2b2c5784ab58d2e10c43398ab1167a2be2432c00708ce1474285802f034a2d04243876b035e1b4c1c7815306fa05546aa846b004200f401d826f19f2329c1308ab48da7119c3b580070da621940d78c4490cb119c369802f034a054c0aa9215034a2d0461e84310d2e054c0aa8021186208540d28b41187a00ec6138865204e31542e38fda90cb00ec6138c3106fa0e2c61c830305ae27f2369c02f08ce06945a08c3d0ed6001c1be814f070a0e2c0a8822f0456089c6228c3918621a5c21886d3007601ec613830305ae2e840c6869b07f11dae0178467034a2d040a9814f16021dac0fd822b044e2dbc4328c31188a313461e8c39006e167c21890e510a21f940d98e3d05a6309c01d810890cb00bc23381a516822c043b581fb044e2dbc1be838f04de14742858487044e06945a0851d02a6053c289815502a2008403d8acd0942036c13d886500e610c45b14b6f988235446ba8d6d018e3c942e2868d0b3a2c0e3f288510bd51dae580802f08ce06940a981550ed62c0c6208d751ada1a348b8802104f600f406382150c2f0adc30b87de960700bc23381a502a6055490a802f08ce2c043b5851d0a1606945a08487071e0df413786d3007645c413d8b0300e621966aa8cf11aba2cf44329235056d2c0e6228c3d08622c0a59ecd55042a33c23b5c76b156606945a08ab1167a10c45b6cc4516c7098467c4b3d834a2d04558815302aa0084011803b160609842358cf91d9e3f047f64b03986231146268c27042a1a5c2e28fda960300bc233822f22752ace6208261018d2ac65598c3c88cf15cc1be838f156209bc233802f000e2c0c580922f167a2d0c1308b4b056e1f8c7d98b631e8648ca5b1c8a916812d2e63a827f1a312d0e674827f18c12cf62d68b3d1d992c065818385071e0a541be8ab104de00bc0a78b010b0e24ac46f809f129e2cf67fd8ff29603119c5818385071e0a541be8ab104de00bc003851d0a162d042438b01167a284c1308cf1086233e259ec51d0a262cf25a0c15302aa00fc0104b0196060e3c1be8ab104de00bc003851d02a6053c289850b02aa121c0108b0124422cf676684a096070e3c1be8ab104de119c01780070a3a054c289850b02aa30d46128c3103fa128459e8021007e121c61e8b031d9a42d46224b3d870a0e3c14a8c35184a09fc4564b038a3a142c2438c3d1d9a10c46224b0195962b3653a89cd013e286a565c07b1382281404f89f8957f19cc14b4ab384c233c2558c02f0ed7054c0aa81a32429119e2338573871e0e140aa815101b6133e24f8296895f054c0aa890f0041119e68a8c41005e0e3c0a9837d070a055414a8c7104fe22b4010803d04de2b2c063440785b22bb20d8c37d0a16181c648823881371a3c256404da016101a017c1b1005e026c606804d02aa054c0d2802100920504653404d8362013404d8d6d181a31140aa8153005e069401080231aaa119c67c8047194e12bc09a8cd0895f05540a981a50042008c6228d6d08ce33e40238ca702f62d0a233c4331682469204dc15502a600bc0d28021009a001c1c7837d071614642d6809b0c1e1a6480781af045209bc32a86531fe6104444386ef0dae1b0a0d7c5ad0c1e403c34c85e30a3a142c1c58519217a212437884870d861b5c328409b800e00bc026851d0a26) (ReplayFast.packedGroup 6 0x1dc0288c611572316a5a2c0c30be5224630786b70b6a403a3b0c0a3035601045b680c30ec201dc02a8b448ec3028c0d58043008201140098b6d0186414c42a87611122414c42a87ad1f12030c0038d111576325434b860f0bb617c47a78d250b8e16d469486b70b292246061905310aa22423b0ccf119d2167434b85c90bd906ae5b680a30186001c0a98155184e2dfc232848303562f8c03b87ad0f563e2440d8fed19e234440d18841004201a43b04be382a6055402780550042068c67441ab81462db45bf8c2700e2030c0d5823d184a2f8c03b4c25800e120c23280c30f5a414c7c488551fda22446884be382a6055402788a500412dfe80e80a296db028c0388007004600ac0148027184e446c5a5ccf1193e16e45c7826d03a60bdc1204ab981f206ca55bc25701792ac623e84831aa11d860a7815518da3184241810584da02f2052c761014a04123b0c513070a0e2c28c86c30e961d9a2bdc465018b167420440a58c1e1d8434d8682814700bc03880c3000e0e3c1c2806f00d20a540529013047a028c56589fb157227e41528a0c814701c4017806f014a08f41c28069071e0a54027800d0186001c24a84af018a34646748c3501463442257c44324390316017804f018a36146808c4d1aba028e21c80a2818b475c809802f009e40ec3f7905300ee15ec1448aeb156210e45b640a5805e01a4037806d009e00340388007156e09040528495128a030c06284af18fa31d4632903f18d912be25787ab20a6206c42a8abb108246446c24abb9a3234848728d10928b110c56a40c5800e10b456a80c50872332455d8135193d15ee63a843918d90296038802f00de2adc120806d001a02942168071000e03148dd9088818b334455d8944814b01a4036806f009e030c0528c4519a231d468c8b4b01890296061800d009e01bc0368069021e147428980a50941043e6388ccd188234542578025011615ea052c019000e183c2dc85db0b2a01a4036806f009e030c34b80a518ca317461285c9004a01dc3d590531036215482085ed190a166c35b8c80814b01bc027800d018612bc3d687ab1f121edc40d8f5b186a00940458f431a22001c2dc800d029e054408780a508ca10847da44af80ee3c9c2574b3d9f061d1a56ac4791f692ade017806900de030c55b8b4b15aa10845014ad5a45e10fc24a8d1504fe31c255bc385005e01a41c7806f052a27ea061c00703f61e840618ad5156e2e3c5bf4ab78442084c67c40c38f42030c0fd809d181a2e3c10a8bf8928b04d465347a183f62adc5c780c3013a1e844a2821d18591e8638b87a1128b07ec55b8b8f00da00ba3d0c7a1156e07ec5c780c3013a175c4a2871f16791e8655b81fb171e00bc00685ad03a2030c04e8be30e3e1e841ae8b3d071e0e14033829b03e52f8e0fd85ad156e2e3c017800d03a2030c04e81a3071e0e141c585190676251403381f30536183c2ca86d90d8525161038944971f010c5c74ab781862adc5fc821118021c7c6104ab784262adc5f14c2d82763312608cc2d1822303261cc70906811e8e3d190ce985b30b468c820119f130b6107821b19d130465fe820317f12e3e2dc826d039d20de23e901c8187030c23dc039001a00ba228c15302aa114208bc15302aa164401040c380c643da003c1171ae2030c003847a82e300ec0814007828232ac09d8cd500da41cc003416f82de05c441b447b88963042061c0c308f6030c0318c110186003409a9213195511ee0368cd4818b0094793808b018a1eaa061c0070186360408b8d7108f635642ce84951b1e2e3c01180390086304467e8439043630b42048465053d30b608b8d7108f635647c4885121c92e3e0618d81022e35c424a8d8f0b8a11ec6ac859d02a6053c0aa80b5184e008424b82571a3a068c63c8cfd00b20a2401b8203171d11ee022847b20390a7e1c7837d029e055405b800f008609c2061c007018630446168c308187001c0618c391a3a081c08b8d7122fa35641c78385092e125463c8d8f053e0a2421b8afe9873030c08b8d71071e0e142eb8fa703e9030e0038c39195630f468e822d018530f60038c39195630f467e81fb022e35c402a8c49103e206c81d8cb49893045c6b8917d1ab216ac8154c3d8466030a61cc38f02a60df40a78041187209c40db81009873053c0aa80b4986300e40404c2d871e0df40a78155046a00bc13880390169309e0a98155034a01bc01047dd8b5600dc3ee8ff0971f3bd47f84117971e045c62484a3071e0df45fac2710a3a053c2858155001e02d40228484971f045c62484a30a3a054c285815500862e3c0368cd500c604ec6084be9808648b25c7cfbd090a407208bc11718f202640348006822f045c608809900c6001a08bc099022e2dfe037802e822f34741038099022e128c28e850b091610b421f84331b023f5c6ac41178116014468e811719aa0094793857b8f5609fc06241179a3a00940288117087a3c9c3d687ab1f122dfc40d87b1061e15ea5bfc5710b92173c6c08d950f7611147cf8d588af7054c0a8806d0255045e1038d1c818b0674866881b03be076c062857b022e1e5a5bec27f14652dee2a5817696df166410785ec96c735d481d8d14968314cc1d48746967b081c6964b3b9e760fb2580c06f22e12bf60a7815103192b5610382211a312b2e28e85130941)) (q (ReplayFast.packedGroup 6 0x305408b8c0d0892028a08bc59d086a21f2051c15302aa16b42ea86a70146045c0108651034606c2238c093009e0274003800d106d043e0348573092e2aec049804f182a02740618c09184e008c0228041008630145f88bf9085e134c2d582f3021e3e2460c885121ca2bdc606409388f6054c0aa80632436018c2b98063005e11ec0038b4b02aa0e3c0a98385052a024c5a188ad0041024e0618471085a001c23d8063005e20dc80e8465090605540a780b504ae024c0a98149089a35546a880210d2e233a238c47b1fb905262d58148889f16ac01b810e864f300404e837d071601040218bf106062fe41219186829300dc558410f8be20b7c8984105806e16ac7f84093829e055405a8647016d013e1938093000e14741c78513070a309c082802f00d20a543cd84a10126013c1938c27020a00bc0348007070a0e3c14a844f0b5a175421686a70c0e043c119836b20260ad2087c437127504161938c27020a01a42b94105809e10b40039097020a12540a441058a3a144c2508007064e20da027c327000e024c061838f02a60e140aa810f020a309c2248497052a1254917894b0042013c0368837070a0e3c14a922f129225341c580770f5a1eac40d90cd08e240ec61a8c65198234b443f871f066e2dd2238c51d0a26142c28c8c4d1a423edc7948cd8821f0c9c61387fb0ae60c9c613810f00aa0144632410f870a0c9c613838f052a05540a987fb0042068c08b810f0126001c84c80c308e21a643048c6d1a2209fc421894a8c13068c049800721320c9c61380c3005601dc3d687ab1f12206c30488ab08ca462c2048b431c6d22ae0618327184e024c00381a3070a0e3c14a85d50b5a01c40a78155017a194412b81b10fba2d0c421c605122118260a7815519d2182445587dc8ff7043c049800721320c9c61380c3071e053c1c28155009e01b403482950f3648bc2388b8f04da08cc05e8465108600ac03b87ad0f563e2440d84090ff615c438c81df1a59210e66481391a611fee01584090ae2169c0ef8d248f3700642ea85ad156d11c63cd84711aa22d8c015922a8f37053c0aa8d011aba00a43ee807704ae1eb405e8f89231911c60a781550d1e11c412b80bd08ca182481d91670fd518266748d110052210c8c544718da633a43ee8d10821f030c193802f021e2db40278007012616b41c783850baa309c036806922e60a5423880770f5a18243fd838b070a0cdc0a88acb1a22330463283fb08d6022c45f89eb0f36295a565cbe3027233245be8c5c8c1300bc00c80070c122b2a5f1cd3118d22df62358b7c821f013c613806d00d2333408781391a692db60178019064e001c04985ad071e0e145b685d5184e01a414a8a31245e2ade30786990d062adc2ca4b6d9fe611140494b4b829e055413680b4820b00a4015814f02aa113c2388cf108fa04125a2c229171d2aee0aa81510526019c06d487f811621fa55bc513070a0e2c28c86ed0ece1c643614ab188123e047f8444f889e4872455c465156d21062ea800d005e0e3c1c280a51073127c14a40a5802616b41be850b0c1e1a642ca8683014a195e32880b10ca50c9e0a08326890303e407b89c68803030c0a7822d140e03dc4e04327812600340178041028a326438f8cb881471754006802f0086054c289851902a21a9c2248fc90ed608e438b83630256139a049c0930882024c0518007085a425c21b8d548127024c1938d1900aa028c2008d550056030c003814f02aa195c0068069090231d403b8cf90f5a1eac1368f89103602f481084651fa5195e04980a302a6055432b8cf90ec3068c02180208caf028c19380931a32030c02a84011aaa00ac03b87ad0fca3e242d5848105e606cc02080f9194d0c9e04980a302a2309c0208ca7027e0c9c69c805311550c9e04980a308023554613804319f216ac0208ca700de00ac06180770f5a3e243f2832705e512062008d550b5600ac061814f02aa01dc3ee87ad04ae3e2424080bc8803001c0d5c5b7008a4462049c0a300e2001c0a7815503561004011802b0052009c6138ab1169602f455c826d012510060d580a308021d844208c27008a195a3b0c0a30802030c3b08c27008a01040218d5d0d1a2d123b0c0a3035610043b080c3000e054c0aa88391f7a2ae40638d751a2a167c44848399a2215cc02a883900ed2ae62db919c907348bc55c4761800e2ac4006901c880306ac05180c3000e20e4200800d009e01a441b87611a29100641c81ab0802210624a8d1500aa030c24a849f0ec331c49158840880320e42ce84010356030c2b9922f0ec2014403b8ab98f56414c40d8855091e2aea3b0cc650ec2224602a887c9073028c6138043008216740d580c31072050465190e5092a32ba3b0c51d0a26142c28c92471f6d06ae05180c316da06ac022804100861d8434b8891093e2d142ce85f3107300340a8885110aa3e243f2905305e601dc0298327191a492441c432795720c9a5a2c15119e2327c2cf8d5d0b8a17b442887e51c7a04d492548918d2e011402180410186001c5a28cf1193e31b42cf805100ee1eb482987e510aa06cc2f682df0b8e17146b08d65112235725a2c697008601040618b4502a220a47c487b310a201dc7a7805100a6171c62e8c85066a41125a2c69701862d145bfc8510be52d162ce82f301861f945a2885520a6) (ReplayFast.packedGroup 6 0x222c3d38bfc9f473b6c6f482171d6535661d48d58864320241904fa1807209ba7cfc8970fae3c9a79cc24b052a3db4060865d1e722dea7ccc1c510fd1d968d891e70ec93e4e03081f69f23090c11d806120513e3e01d83089e733ce48f04f858dee157a7c1c4d11dd53d9e2a38c709eb7411486e4f41849639f2640c641190139f61f18e7c9e7f02b41374f3d8dfa049c19d4f2982220c7a793c54b1fc53c96059853d210d38de1628d511e9a1cdc71b4f0b87820d341f6470781e21c1a77ad0150da13b2e1ce87449d7f1b7475bc781187939f63398f989c8b19143c0894c9c6f0b147a683dd0e721bc26d1c5d90e15367e0db82728cfb19f47ec425384a611826cdc74b061134d63378d349b2b190c72a4d8f8c0a1caa6c2cca711312d161c08389168936066028d759e7205d26b8cc051f4205d22aec55d0ce603649004d69835233c26a0c3c71a8135868f08fa516f533d63408cf49abb0e041814d59910a1f1c1d985331802210c3a383892255355639c824f072935461d981c50dbe0c126a0c883111a2db46534ce18166338269cc1c50dbe0c2269ac55b0ed103563628c64819f03540674d31836e186c362887e9a5b22143a340d781ae422a163c153058e3d2a692c533075234940ad4d0181a63402694c0ff240534967b588209a43070c80f4d1d81fa03fc0104d1989ae3e4268ac3b307120bbc13740cf819e0082688c38906f60e3c66c4d0987120dec1824d01819a008267ec2c90d851e8e3d1803499f30c141838047039d33d61f28f9688c3118430c4cf1858e0082670c53d02d51c1e362830a8e031c1c3804cd5852e335414d4cd99ec644541ca4cd580ce07da668c4b90cde17fc3ba86b092931dd44a44ccd85920e52664c3951ec6093c2ca484b80d6212a660cb3b1fc51af635e8594997314ac3138746996b19f42ca42e985d209da380c7010b2932be127918299570f047ac4ca78f520fb2258c4b1210d328e1dc80b304e9327e1dc80b31ec1324608d854902e91bee31291da8de3165433581ef067119ae37886fb0b29199e333866b0b2932261629124990b12e435845558aaa1282640c3b3038a31f612582708cd319a433685949597153c56544498882112259cc05916712dbe2e48b6e85c70e7c1714c7988623e4a63ac4312169029621a80a496fb16ec5be4c7187a246fa5a5c45b1695043e2e2810e98db166c90b409d8b520272634c3a1224131961d9919a98c308548714c5d806e451262dc05920411e660cf87988f3f067c3cf445987fa1162124c19f0491315e1d28c2c980b152c60247cb879a1f2a5f6c54f17d92bde2a78af6929b0edc4a648438752210a379c55b0de520de29a88368803018c2004c55806e462a3aac53f0ea907362de81cc98a314ac8e048498baa21222f8c43720f500d601a85f0989b16cc8174c4984123d6a332c2830c1619925b1c55d16c5123e2dc848e83eb16ec0fa4c45809644f2620c3b123b930f629f91fe986b08d4785445388a6401a443c06f110d30c60258eb68a470f4c3e8888f0a9630140ba86e3021a139a254c5230952158a616c5312421309629883ed0fe6484260ecfb5212e09ba262c56d098930662a588830fa2223c0bb8c1585064782602c3d30eb530061d485330f8e22140ad919710412ff629580f70752056a5fcc1e520711f2e2a387ca97e315441f0876697db116c25984a097c714d4260856e96fb104c29e920496db152c3e8888f02ea0c543ad4b6387c603640c14b4b9f62121a5a2c2c711552d0e093903c95ef14d4259856e959712ec55dc4a10a0e15ba55cc549022605d255bc3cd1ecd2ac61ee8f408abf157c1f38766929b1b743a849498cde02ea49dc38906f206dc13848ab852e0a6c048918e90ff0ecc8798304908714cc0ae46f38cf61bcc3b1484189761aba41bc45b0966122a3fdc15d0f9e22343a347eb897615ba3dcc04923751e6e3278e548c1319d42ca45738de6423a289c1b70485142e1558a7c891f010c13681d288f711dc23f851e864716d4912432186460dc419041678082059c8468e7c88e3015424744498b3a441c83d4401889630c2193c7e520f907d6024841a821f166487a40c38b623fea052c20d20b1028e02f8fbe813b0b7c0d94093a006077a027c0070a3a0e3c0a98513070a05540278093013a043c5f680a31812029484c8c05085e030c5fe829504fe07d4193894b00421e6c2504327809e024c052809d000e42641c2810f071e030c14a8bed17fa09fc05181f5242630140a9815517e2134c4a88421004107d628e851310821282061c04f0126028c60480a5013a001c84c8c05085e030c6138b4500822fe45f8913708023002052c04f0126028c6048c0d08761a5c0878bed013a030c003814f02aa02946138bfd04fe42d47ad8c050fd6120c3fe80bd0363095c15c40a59812303421d8697013a00340228041180a115c5f890b5064e134c5fe8bd11f22171c2e28c1d182a19cc19590288147043c1c783851f4611c4087804f0126027400380a30362175c5a281f5014a20da0fac5d703ea08b404e8bed182a0a0c6108c0122fa30141be838b184e010438c8bf106061ee460c41b18146013c049809d0186001c6068495182a1a342e28c27157201046028bf1086a3f6a051c471009e024c0878bed000e2ff402c8bfd013a11f455c8495180a))) (q (q (ReplayFast.packedGroup 6 0x53c678cf6319e20e52577ca2f24b2497c57752638c8e12d47925261910a0dca92fc2a11401496e1ab834d13fd27ee92d8a13055a27ea92ec4f514ed496e15182a713f149661508a18a36346448408c90850b0f3c0a68284a233052c07d91b123213cfe0a88f3f03050b861a382c101ea0b8488c8201028d0b8616083a101ea3c9c8be82e0a2330f4c08891189ecb31c47b286faa233446479342858fa2201c4068173050a0c7292bcf650e8d47ee2da91fb0ca148f61e5923ca4ab16b47b752538b7a1b82928c5f70e513cfe074839484ab006c1658254866306e479f40e9866203a2927c01b002e036a35ec6bd0a3d1afe32586db0ea103a607486bf05a149362da86e0a047046c8114ce187723382925c2031bf943d61e690f4a3370f748cd4b6b966e06b45b551d5a13647543a84147879a152c088814702e9492637e812ca3af0f548eb51d987624762923c2c1100949161cb82e4a487011c1374b4d872e0e645a64bf985962fe2920c12716c5436e0ce90db03b948fe1ce87469113222491a46f98dde1be431a4ff98bbe3fe291ec7d510123ca291dc27d0fe948de123839f0fe93ca616083491e5148d61d18748a46747ec32c4bf986c62fe2917c34905c947661ea91d8a45b1b2c77d4d8187ba07941e9854b17f2360419c51a99ede183c8d4522b9fd61b823cdc3bb0f3548a61dd86d70ea548861dd8394a43b0d8c19c521b837608ea90cc28510194856137860f22e316e43284805874245c48c8455f87ce1cd40a88f630abe3e2a18fc349063d157e31c855e8fff1f1c63444ff8742052c3ff8805101a1e9c27f8c689ef33de46345185874203d48c28c6888cf0eb4233521380820402233c3db0ef2119a908cf69102d462e1a2918aa3330f5c1d69198a27b0f4c89e520d859a0ce2762c1e507ba3ce2281c5031d89482e0f283dd1ed944961e39124a413112c03f520589961b0a40cc2c1103142c639490b10e55480e1f180d9241942ae855823890330d1440c52018036004405b51ff803602da6b0c7d1111e35828dac6cb0a5603e48da50f58a8e43d28fcd1911ed6314244cc3a91131479e1a9903918d1477636388269133224c44c8f49194d476e0d181a5047547663c291d786c20fe28e9c78508cd45c607d9170a38306e40588272a37f1e3c23351b3807202da8d4c5810d05192629d8648a23f08ec8d482409cab0f5c23346498c921b6c3a746378a7639543a986370c92447a1afc3d506be0fe2616c5d50b291f3616087cd18591a06340829682cb0f740f2835f23661f5c44b8c0523c21b8c32e8164a3670d7c1e9854b16f605d4060810d15620e245fc4f4987523d228d8c7c50f92203440191d8a35f0964406512783ca449a8d4c03d23f146963bc8132a0470f3437490230f95468e0f68294a33f092c7b08271008607462d981d0a3371f444478d71071235828ccc24b1ed2224c3e98d60a32f1b1439251938a6631a28c8c3a10a5a03ec0ad518f8a6603ec8e5518d8f8e205c8c5c3c107d93da61d485330f8e22147b44d6187a63582648c3cb19213da64218f690e8d461e1f686c51e89452e025914aa30b1f2440182e09e931f1c4428f4905b620828bec8030fa945ce1eb83f8a2e33de4172516f91161e9c634516d8022005c03e4fe58a660ea47f28842a2af010c8ab5169842a084c6f746d58086010418146cf9e4e420462b45758daa15d43674cb58cee32d2885c0bf2215459618380470609453e00a800d01712db61e68b6d0f8945362a583d302e92dee1e98b7aa28b442c01e8302a283411403f513d87da3cec79351338ce64802898c2510152117a897c6c52325449e06c9126a25719740608298a24f19cc14c503d8b6a194a0e4c0ff03920c222fac5f5207944966c2875ca2430944231511b834e069414b50e381ae438a88cd1b3063944568f083d30a9645a2885c303211e073a880c5b90ca543de0f48298a1eb1ba43af50f3858a1b7c36c86f0a0ff1ce483f50138cf219fc2ca4123911e404c39883cb029a1f444478b7b06320304406824505350476091811d0041438e14c920903da008218cc3cd0a96301418c8174a1c30f5c3c783f8999b1cdc66650dd8082010c18450cf85360a542ee81f69a5314f41da8d28a19342bc856816aa16b132428f50ab8c0a01fa79ec3df1e7926564ca8020a14b423c8a68302a13f220c3a34d718a960f4c3e8888f1ae142661f091d2a11f0c0c2de8306a11b0f7c19c508b80da04c2844c6dd187933e629786250e911f0e18285b919f1051e3ea87c3028d41f60738102a0f7006c081506f80ca04aa82cc5ff0e553d167a28820a08f18043594fe58f9e3f923bec3db0ef940fe0a587cc8efb1df469a503d8bc21c8a81cc7f307d940ae296902aa05f14b41cd902b81ee056a178c38905e209c22afc55f235e02ea416c82d07f13e861d981c31f414086857803b20dd1c062ee86828ceb156c3b487670cea1c026c0c6e3021a360280ec21d0442081c76c50138cba4782806c3a91e91401e2fa872899fb131c37786d919f9118631a84610b2935d61e9854b1aea478279cc3d31e71400e16283369fe71f4479347fb875214cc3fd4fed826e37227f2c88d0e913f6e601821f181d3f663e388429fa7040c1814fbf8ab61bcc30487689f6f15241e987cb023635d2177c2ef07293ec640387c49f4b) (ReplayFast.packedGroup 6 0x20b458b8b2116622c34430834b17252cc659087130e1e1c5c2fd85b30b5a16c42fe821709d620b458b8b3116260d147758ef71d7a18943138148966313ac389870f0e2e17ec2d985ad0b6217f410b882d05662c5a590c4eb0e261c3c38b85fb0b6616b42d885fd042e20b458b86f7166a2c845948351158e2f52590c7130e1e1c5c2fd85b30b5a16c42fe84eb042e20b458b86fd16620acc5904b318e261c3c38b85fb0b6616b42d885fd042e13ac4168b170dc62cc459ac2b316192cc659882ab05620acc57f8af10772467a598c3c70a8e470c1598899155d2c5e5cc8b1906aa2b1c5df482d8b2e20b459a8bad16320b4c1a788619dd63bdc75e86250c4e00dc430482d85620acc43f8af089d7085c2fe85f90bf620b42758b2506ae2f02275c4f70bfa17e459885f90bfa085c4168bc706962c5c38787170bf616cc2758b358dfa0b145b08304963701847144b1786ae2c5a416c82d0e261c3c38b85b10bf617e45e88ac79f063bea416c4eb0e1e1c5c2d983090e2617ec2d885fd1dd64afc01d8437209a37c2275c5f90bfa20b4588821717361c4c38b85fb0b622e9c5638f83174e13ac5d04ac78bf217ec4168ba10bfa2c4410b8b9b175613ae1a58b970dfa13ac5d4482d8e261c3c38b85fb0b6617e42d685b10bfa085c563882d16362c945e08351245a2f42596cd8523852c6e389870f0e2e17ec2d985f90b5a16c42fe8217158e20b45968b1b16621b2c59a8b17068a2eaa59ac6fd09d62cd2596cb2d0e2617e410b8b37178e13cc57b8bca966f1c4c38787170bf216b42d882170bf616cc2fe8ac7105a2cdc1a8843716d62eae389870f0e2e3bea5b5cdf11d7a0b7c0318e291cd52cde59b8bc706a23baa596c7130e1e1c5c2fd85b30bf216b42d885fd042e2b1c4168b2d178e2cc45ed83511dd61c5c2d685fd0e2610bc21b8ef708de37c47798b69880238c2596c6cb17be2cb259bc6cb1dd213ac1a8834717921bf45d74b2d8d962c6c59684031dd213ac1a28b350dfa2c5a563d1fd129a1afc3a886490e9e14dc5638bcb178213cc5e34ac7966e2c945638ba117a22d7c5e7835101f606b404f8e5302ce389a59bcb69166213cc59b4b6996d20d4475a8baa96d32da45f08b6b1d6b13cc5d34b699d763ad426882ad16d12dae5b58baa97c306b45b584f316d12d861bb83790f76221c19b482d8bf217ec5b08bd6842f16b42fc870f0e264ad410b882d154d2d8627b8be0905b1c4c38787170bf616cc2d692ab042e20b495a84f7152920b695a882d055e2d825efced71df63c4427581ff08062f7c95b8ee4842f1c4c38787170bf616cc2d885fd25563fdc0428f2109a2384476b82171df53fde7fb85f915253c867908dfaa5774aec6f081ff1be14aee4438fa28a1b14342b74f2ba5763caa95cc5fb01094a3e1d5928f07f13fde38987170b6616b49558ff7257106d601b81ff036a3b943f184d11f6610327fbc7130e2e17ec2d985ad0b6217f47fb41b5836a07fc16c8ee49fef021441692bf0c4e286a790cec1042e3baa770c0c71e0a3c84770803709a23fdc2064ee1818e3c8416c8ef29da73bdc76981ff1dc14ae677b82111da54ade37e90bca55717f42d885ad0bf216cc2fd87170e1e1c4c95b92b915ee4aaa416c3ad10594afe95f92c1828a10dc77552bf9be24af609e87bb1ba54aae2fd85fd2556282a7c0cf8108194aee2688f0ca5734ae45928b1d0c4a3c3477b8ed31da23caa95cca0509ee4ae459886251e194ae621b92b90c4a2cc295cc0851c194ade38785ad0e264ad42fe8a0ea02b18a457d4575a02a15d2834c53520d215ba95ac3b10ea14ace3c18c3ca5631e2c3a950818a7205aa174c3b307120ba25a2d00d210205d2422cc6921022ae241fc543073a0f1c2b1883d107e211444788850f52470c3a283ed0dc61b141a1872685930b248098b44a55f0ec43c48d94a40b0e840ad4f9787c63e5a63ac20918e91afe1dd86be813b00cc04e512181a24482167c2cf2409094e33c8252a55b0e3c027861b06fa09d20b7c14d02dd22ae88d88aa962b043458a4b3d8a4a2cf28f1c06d23c52dce1e68b72a53f0e6c94f4f998b5e3e6260cc3c318312de61e383c307822de2955c4f909ea2c7a93cc1a524f14aa6182917b06054a9e1d38744a54b0e940ae52a39a820dca950c39d1a594a7e81c815ca53b3dac1b9529b878a2ae281bc06b206d3fd61e28ff4a4db49b44f052998a22146c2505297a1220c0a94ac06d08554a4e2f18594a4bb13e492e421b8436080476e510f90c6443a230c595049e1182948c58108554a3e1c0837706092d0e13c8b43110d4a3600e80b4a507068c9414d21876609c46908274a51714fc3ab4cd587120b1466a5289887e3182612c3a518493f6e7ed821d044234ea943c04508314a161cd815ca507069c138526ba4d62772940c5b90cb149fe41786eaa4fb10f4566527b8c36013a93cc5e30c6538d613182611c6949de7da84130f3a16ec184527595de299a178c3b305e1407680e92750412087c6f15275a03a379c1028dee99bb161466e52738a7a1212934c1a324d149c620b80130b2949be45682a3115149b65168c91146d49ae4ef82ad13cd33261d98cc892232444151890ea4d3069411c52678b6e104a932c46f16b5497e26e849aa0070194033900295df28cc1518a1c93f727ec5775259876a)) (q (ReplayFast.packedGroup 6 0xe4c28883870a12068c2e98d570c92362c7fc85970b7216f40dd8d831b12134482f8405006211942348c471ade4144225829518ee09fc5c24649846a089c11885d31aae0fec68d8d3b03f61ce439b8387071a068c37185cf06260ce432485950b2e16e42de8d831b1200d435a8ca90d3e361c350870f84fe127c63b46a19a360c4c2e781fb03ba1fb441786eb09b2028c09e8cd28d3f0a0430590da8c93346c1898391070e176c14b8d8705022dd42118b7709b6050c66980a31951174e68d8d3b0e720e4428d8737072614441c38509071a068c2df84471ff216546c583390bb60c4c14b8d8705022dd2257c03d0e72146c39b83930a2214240d185fb0b7e3fe42ca85c30bb6174c43c85f31fa21a5c6c884af1aed17ee39c8391070e1cd42fd8d0f1a6617248728f4f1a861a1434b85db0d063e9c69b45fb8e721cdc0d185fb0b2a170c2ed86491fa2357a324c59d0bdd18766c890e51ab517ee2dc85bd0bba172468f8d270d263b1a2eec87920d6364a2e9cd4b242e16642f986971a7e01ec69b457d8b3a166c6b1457987624ac2040c061045602022bac2310109024e02c820904fe024a279c78f06ce45ca275c4eb154e18ac54444eb8c52189c54544e18ba2177411e44dd8b9217ba25ac5d10d3e181a22eca25141a0ab453740938b92024a22cc3a70c4e2cf20f1c3b70a6e471a0b3c2f922ad030e06f8713085a078c0b380c3045e1eec09e8e908187030c21687170e264afa0b3c71301be030c0b3842d08b237ec3dd81391d39116609e81431d3a43b47374167885a1eec38981e301861c5c216845902ce08d495f44598e261c3c06f813d1d51059e38980df03c6030c38b816709a2169c0fd8459006e0b648c4813d0fb61f8474f881b10e2125c3688e3b0af2316a22cc71308b2037a0b3c42d0f7610bc0b340c3885a117406180df0e260124222445d8196106222cc13d1d1511160a281431b91078e21680df03c6051406f87132579103609e8dd283c710b4042416f88ba122a06fc0df0e2e1c4c065816f1be200fc69e416f8e261c5c0b780df088a1eea0b4c02503c503860a08e6a81bf1c4c38b8eeb0e1e3bec06f8df10be220a43d9802b02d2085c76d80e100a63a643dd86050fe1038603b81fb01c1085e02a81e3840e01da0b7c13b1d31038609d87f11d31037e0b487170e1e1c4c77d8eeb0b4e2b1c06585d302de3bcc06f8e3108d61014411882910561e94070844d2096181a070c1fb046a458475e40df8e261c5c0b4870f1df63bac2d38ac7019600e406f8ef703c63af401b905f103e2094414881b10e21e9410b81fb0c0a18041178c5d1db6095c2068ef92076016c3dd80e0881b206c7b7873b0d9a127c2bc8c5b1c85085e77d81e31d7a00dc82f88290f4a169c2068459042e06ca22ccefb03c63af401b905f10521e9440f881b0ba606b48b58edb08b23be481d805b1dbe139407044598d3211343b5440d98ba085e0fe916b1db5078e11a8b8e81bf1c4c38b816f1de605a43878efb1dd6169c563869508d21014411882510ba21c40f1862f0afa1b4416980df1d7a08d40e840df8e261c3c38b8ac71dd605a40f185d318ba07ec0fe80df1db5078e12b8263186a3af20b7c1690e2e1c3c3898efb1dd6169c06585d308aa05bc30386a70d423bdc77c8b69036b11bc018885f107505be0b487130e1e1c5c5638eeb03f608d43008ebd18ba095c13182611dee38c423e8583187a003a0b4c7170e1e1c4c77d8eeb0b4e2b1c6a68d4f0196174c2168437085e37c477984970f763b7c7218e99092a1bf426e84e100ae124477c851f02de07ec11a822f1d7a3b6c01b903b0fd23e243f2840d22c2041404e84651c62095c7358169001d05be24a8ef9092e390c141860708023e4c35384b51c620a6477b846f1465059e775813d1d3903867548e9901c23a2a065c5fd2572032a070c0372311032e065816709d616c42d685b30b2e1c5c387871301c24b040b78e111bc237c401b84d105b215d48c4416f8e261c5c2d88167258237ea070c0e11c1a10dc78640e1a582189c3128de11c2237ec2688105006e3e02065c1670bfa16c42d985fb0e2e174c38980cb01c23c8421b92bb1bc21bf40ff8fa300de07da070c0cb0b6216cc38980e104223b02070c21709d6038431386250196059c2fe85b10b6617ec2cb87170e1e174c389842f1dc23b7c37e8f93036a3acc3dd8401092e12543248e2d1c7e3a2c02d8ed500620c4414485cd081a3d7c0f140e18bfa16b42d987170ba61c4c76980df80c207dc37e8ede8197085c0b385b10e2e1c4c77584371be2059c389870f0e2e16b42d88eeb085e0fec39784eb0bfa16cc2fd8597158e3bcc75e8ef71df6125c3dd8edf0802066c01b86250c3a189c39f873d1c863a6424a86fd1c62103402b808b1df242f440f87971db6433422c80e101be0a24065879902dd085e2798217162e29c2416c2df1cc1192676084d11dad13ce0b384eb042e16b438787130d7e1d3c29b82b3055e2d5c2798b5882cf13ac10b85fd0b5a16cc2fd870f0e2620b44308bc3163247f44a686bf0ea219245618b99177e2d545de80fb035a027c3148e5702ce38aa430c82d09d617f42d885ad0bf61c3c3898b17164e1afc3248b1f15e2218458e4b17856613aa430c6291e5520b627582170bfa16c42d685b30bf6165c38b870f0e26) (q (ReplayFast.packedGroup 6 0x1cdc6c1868f0b7248946c342bd8d2a0af4044cd331aae171c6b381391996139404442bd8ae200ac23482bc8da7009c112822901461ce439b81a3181e178c35085950b2e16e42de81bb0382304c0fd8c0318361a4c2f988511f12301c1fd869f09a2417c6058405000a00c42328beb092a305c2e2865d0c16209c35a8c1f0da60bac09e8bf68da70e441c3902d05351786292883e818b1ce439991010ca209b42328beb006203122cdc621000a209a19ac02b2461022639b87350bc20cd43854027814607ec3d986d3004e2ffc0448d13036310e439c851b0726144428481a3036234ac7fc85b90b7a347c69386930afb44442f841b18872167401587370e66171c90b8ec910a2325c7c482f720be494c69340898146009c5ff87b30da607ec1c8837f0b7e022468b8945233a09d41b48c308143459c4294089887e1a842ed8d2300963f4442887b7027605046618c9701c601b417b81011f7a30c40ab81610112095c61b80250141009e01380a30da615f4427881b18922fbc24f80270146305c61180a30f66009c0fd857d109e206c81d800105021b4c34683690b36214c3fe88511f121c6c60d905f180e06c4618459b804e028c3d986d306d210b41c8837f086a10ec6038c0b0b7e46744328c308afb009c051857d180e16fc36985c903f61ce4399859b20ca17cc60986850d2e194423c8c0a8b37009c051857d180e1b4c2e481fb085a166c2f5859918262b542f7c43b1815166e34b869318162b54609457d8146009c36985c903f616742f785eb08621a343878c0a804f009c40d884f0fde414c36985c90f6607ec39b8733107615f42df81690d4220942cd843f20b515f641d82f90afa207a41dc83b05f215f422084dc909b167421c90849077110c8944825904a10fc44048258bb6440c6bb481f903e10fc21c8d52903f17242f6881f0d2e354a40fc055005601da013c6d30882009a39ecc4920761cf23d5c4951abd1cf66bb849f18e5166e2cc859b1b2625146bd40278f660be439e805503f61b4c013903b1892357c24f8c6e8e7b1b4c013873d10aa414c01582168e7b15f40fd84dc85f31cdc39982f924a505a617c86e0804f015436985c90f6607ec81d87ab0e7a35dc34b816905f20bdc6ce8cb10b36009c247c5ed2066085a0b4c055207616fc39c851b0726144428481a302d23fe46d0416980aa40ec6248c7f2082336c034848f189e46840b4448f80aa123c0488d911f7a2dbc07188551962414c01380768f571a840258fba835f015424a84971b0e31dc2e6903b0fde06bc8298fcc8da71ecc1198d1b0146303c0fd83690f561f843698d568fc310dc60747ab86d208cc0518c0f00aa07ec39c873703461b4c6ab802b00ee1eb43d58f89103640ec6c385db0b2a165c2dc84091b0611a424a8d6e8da730c412b86a100aa176c6c387e1188e09b46c186890da51f8635085db1b0e095c02a839106fe026413a86d3128a1a3c6b747b3814616cc12047b1827e32a22d9c1a30b661e6639c8737185903ce012859901e51e5e23784088e7f04e466b41db8bb61a840ed473d8bb61a82387c495182d192609c8cd28ba744a460344cf8b321a1c2f544af86260c6c66342bb886a10ec6a9423181162ce20edc4951aa5076603d8d928147018c051842d22a5028e051823503f6192440d82311a76089c68d81d919a61cdc39a82bb18ee09fc02c8c5b03b640642e1830f0e7a362a15dc235044e08c405185d303f6192440d8d3b1a360764669803d0e720e4428d83930a220e1c28481a3093e0a5c6c3873f0b9a0a040ee82bb06263fe46c542bb9b0e355c2dc85bd1b06362426886890d5a2e420ecc05b062240ec0ed870f1b0d028e324881b0462089c0fd84af10a23e2405181d90b92312415d805b22ba40ec635849f1a850aee6638c5f0576338c39c851b0726144428481a30bbe3fe435085b90b7a332c66b8cdf0d3e125c66742bb86260774140849f19b507660518227198608c409e8d0e814707ec1138231095e21447c480a30b86172426740a383f6192440d87370e6a07640518c4903be1ec413d830f0576177c39ec4e50e150aee18782310576219c63542bb83f6192440d901910ce321a051c227046207ec25788511f1200f41c3838d05760ce426780a3192e3b2468984471fdd028e02f80a3084601fa267c227007a1ce439b81a30d42165468985bd037e349c01a9031192d0aee39c851b0726144428481a30bbe1eec7fc86a1089616e42de8d131a2e347c34f8d2683b307ec11382310c9212bc4288f8910361ce428d8737072614442848735034600040ec85df09ca3fe4350870b0b7a0c3c15d8d1320be349a15dcc4903ba09ec4268c6f20be320a0ecc38d070e089c11883390722133c39e81fb044e08c432484af10a61ff440d803d03b20aec6248c87062631aa15dcd0f0576345c39fc44b1fdd0aee0fd8697069a0aea0ecc1d90e7d1cf61c68387044e08c419c81fb0c92206c39c83910e6e068c39e8295145a1cfc624828118fe176c350859518de16e424a8f7518f611a4639473f8e721cdc0d18c670506348c2ed86a10b2a344c2dc84951eea347c2348d168e7b0e341c3822704620ce41c884cf899e219a324c84f103e08c411381fb095e1922350c7390e6e068c2df85948d3f168426884690809192611a82271a3608c439c83910a36) (ReplayFast.packedGroup 6 0x171401886870b32028c0138391070e031460382210bda213c40d81670112344a0b3c28108e1031600285c500621a1c2cc861b0146009c0da81cd018a2fac0b38c1b220e0fec2e280a3004e134482f859b0002307c43e8f8717fd03160518687004e088406241cb85ee072a0e6c5e51fb6009c051800500621a1c062ca0d0972280a01ad00b042d00c605180270e721cdc0d185b3006a355c6c18b8f0b72311c2b885950062346c2e185db1b0e0a040e380c5181d071e103805522e900d624a80348383417c7b98fe6806b009c1c88387006a0224013820904422ffc062c44b209d00d606280350146009c39c8733038236448808831097e280a0e0c0a3004e171434690e510a23e240e381c1005600c46098401189507060e380a3004e07040e785bd20be364a0e0c03d0381071e051802723be20c4011857a818b028c0138391070e068c6ad8d5f0b7215c46898297050221dc57f80550896301a01ac0a30e72146c1c985110a12068c01a861d21ca16e42b88ff90bf6368417c8c6d1b3900d6427881b034600d46c885b90ae2348c624849718fd00d64288f890b3a028c01385c50d1a00d4592844b038216e43d880c508ca00ac20441c1804e304c40e8449038100d6427881b006a05a6013810f87220e1c0444035804e0e441bf8387052e00d435482751a3e10041408471182500d605180271a5e0a042388aff0896308a002c0a3004e1ce41c8851b0e6e0e4c28883870a121ccc39a81a3027e354c2d98d6f039a00146b985b90ca218d42b88ff90b86176c68b82971afa35dc104828121ca2c2457f884f0846206c58286e903b900160e682571aa616cc6b7859d07f6028c01387390a360e4c28885090346186c0b48d7b038e34dc0028d770c161a1c2e2810f10a2213c42d862d0d5a087c49188470d6a1b1c6be8b11038a3fe2002c5b31ade1a4c0e681a30e6e1ce42ed8595038a16cc6b781c71a6e087c0b48d7b1aa6028c01385f310a23e2401a8ca5000a17242e38d171afa01bc3f88ccf027242bc60540059af6354c7c48d6f0b3a0fec399905f09a200142028b33161e18848ee41c78b6635bc0b48d7b1aa616740518027038e345c85e817b061e0cac6678d7d0d6a171c34985e9109e21d426d86ea838f05a46bd81cd1aa604fc10681c7044616cc6b7859d0146009c3d188511f121b4c62186930126415c63947a389ba083c87e8c0a844716cc6b785c90b3a028c652881f006908362d98d6f0b9206742ce83fb0146009c39c851b0e6e0e4c288850903463fe415e85951afa32942ed86b5006a3ccc6bb41698b6635bc6a980270e721cdc39981a30b7a46ac2b88595194a170c0b48d171a6e083476441cd9aa616cc6b7859d027e028c013837f0e660e340d187a3188620c46b9846f0da63e2442887e11af616f48d58223039a426c2b88b2f15e6451468b862716de302a3f0c6c5104a1f82418c7390e664a02412cd5308de20946a9873309a22f72412cd530b3a1b4c7c4885108de35fc38a8d7d0b8e13442f4862716c91e8e6a980a3004e010c32d81cf05a616f46bd882505ee32943d186b51afa1c546bf48258b6635bc0138043039e16f45c78d73027e1f863f08d7b1aa61ccc2688b2b15ea18ac599481f9f12214434985e88fc3087c69b47b780c201f2111c5bd004e073c0e6803d1a6e088c60547b18e721ccc8b84797a0ae31ba39fc0271b262e3c62946d380621e5a353d0ad189519266568b8f1855174e5938b1f0d962c322cdc59d0d6a17a44288f8910de213417984050d9a166c60943358e661cd41fb856d0f290af60239194838332b48d58d92827f009c28d8509090e2e3c24240f38d4e181a051c42d014603cc09f40a3814616cc21684412252355a0dfc60b0d0e18ba09fc0a3085a174a079c027209d028e21a80a28107009c04140a3804e16cc21b8c0f085a413a044cfa71601009e0518027045202242f186a101e610d43f040f3980e11046ab40898346009c2b881bf038216f42dc813f01121b4c112822903f60af43db83350f6203ca19ac1fb004e08a411286d30112068c2b885b90b7a04fc0e081bf057a192469d40f3866a03cc39f4335998e014c19a90e5092a350a079c0f30272337a3f7c4951b3903ce2f988511f1200d40798139191e41e461747b79a6e04e466742bd857a35bc6bd8d7320621a4c65285f31ee600d215ec57d057a1ec6349868d092a36422bec1451a750af601581451a8e444482f413f827e1b4c0138225028a34ca09fc027034615f2044c027034602242de857081131b4c0138225045207ec0d18089057a178c2b886a10b2e07040df813f0f621a442f688511f121774699813919951ec66ab8cd3005611a40298858826b1a442f688511f1217746508135199504fe0fd9031027e34ec6998d47193a1a4468c413f8d2a04fc418885510f21ec209fc4ad08d204fc65045dd805643ba15ec02703460af42bec5bf0ae10af615e80890da6009c11281fb0afa16e40e081bf1a7e356c6c985dd10a23e2401a8139195a40c466b457d804e068c2b8c7390e6e4a4a15ec02704521ce439b81a31b06178c3db40898da6009c11282290e721cdc0d185c30d420af404487b71b0502260fd80270452089436985c30d42068c15e857101121ce439b857d0f6f16e42ca457d8afa364a3d9cf890be115c634b80270452)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29469780350e52069426c8570806b029469780cb0186029469780cb034a1ce46c684351ad600d439540cb9a9e032c0d285710b2e1eec0d784d98b5e1c920d7cd4f1b5a000468582111b1a485c42887e5056e38f462c90731975032e09e8ce6814b06bc673805b1a9e0c441c3838d03aa0cdc39c873709b2177c05280c3019625ac2ca40a583aa00046858d4f04221ce46c6823b0e56029448b905d1ad5136667381d50002342c6a782110a22145c6d684e709b63f1c11d8b14835f07546a78387071a06bc3f6882f0f7636b419c85cf06261ca439c87371f8e175426c86eb0d6a36a42d788b10b2906be0008d0b04221eec6d685cf035e316c6d2849f191521960fd80011a16084c0fe8c23163634ba246cd6b1b32000468583910a360dfc2848c5904ee1234133926490c30d4c31746d584ea09c40488fa882ab0f7412582c51e9a0b1c0aa92ad0daa008480191a290bf0e241bd83028c2f0854130861690b32fa4017404d8056013403b484d8022410a2bdc3970af518b637e862c907f15443b1420b8736082a40fc3d5103d20ee1ac8fc490630f5c7b648258ee633da40fc359230120761e98ab88fe70dac8e447e19bb2084410a81fd1db11ece3c785ff0e511ec61d891d28f5f1e3c35847ad8bfe1ac2357c78f0d5d1e8e0008cf309a2341239fc00104c6031a34fc3910d3d1c3e10981fd042a379a369ceab040e375a2b2c3ab0ac91b1e1318e2c8d4f167401b821522c51a8692b91e08d3f0004138465b876e47120aec3a504ca0572324c00107220dfc1384643873a1bea317d29b1e76489a316c36323dd18861d58ab48c3b0f9c14e46138c0601fa2fdc34f035a0b048c245ed9aba0fe22f4c6dd0f0a30f22eec6450ea916f632187548b670eec32287508b370ddc69a457b86a60fb22bcc64518f915de1de816a8acb0d6488e44bf8fe6056a247c39d1e1511e6162835908e30f5419b44498bfe1aca211c369036e0c22204c5370aa21dc42b7440587561b82200c2c1231d0fee1eb8ffe863f159428f42f99f4a2d020eec1dd20190bde94e8c5684470eac27942178d8a3492106c2c1063d082e1e383ec83bb3dac5a041db8d8a03c469241cf8b8e10d42ce9108839b183c309829a839716042c48654836b1a5462d85770c5d06c683d9090835f0c4c14081dc82d3014421f807682cf167c2f6413fa4d2246209cc3a70c4e14943a3407388d601ca09ac4790b6a104a08bcf8b23fa14dc0c840a3806e0bca041c5370af100d62ef905c8063012c0008c271b2d009e1d48f5916810016104821f1a1d000600086a1083e44a4000c1a3006a15c42cb80310b66000400280a3004e355c015846908121a547e040278062000400280a3004e17747c488510d221eba013c00500621a4401a8027160209ec00080a306fe0e3411080831a66402412b8265187e04e4021865b214a05848858cca81070014000822100621a440d180350ae2165c0138b0104f642f4051817b0656359c2e39009026a095c0e54035806216cc0008005014600d434885990106344c049805518de21f424f8d5e8107001401880a3000216cc01a86910bba3e244288b6f044206c42fd40359aae346c01585a308d200d420440318b66000400280a30106356c6c1802b0b3a00c468f80a1841e172434b848e8063020c0d187370e7202846c885db0b2a16f46c980011ab600ac0518027041600c463d805100ee1ecc3d640a1810616cc6c180050946009c32e868b00621ab45064083810616cc0008005094604fc05180270e6e068c5c785b90f6220c431a85710bb602842358c47189e30dc2ce88908143068c2dc85710b6600040518d57022e344c02a88768107000403885b3000a128c22b8005094604fc0518027163a00c62d98001000a128c09f8737034608841038d831a361ec441885e30c6900062d98005094604fc01381a30062020c0008c13180e2e3c2dc87b102d22fac2b886850b8a059c5ff400180c6000408b81690142312c01390ac8143000408b816903461cdc39c8d910bb616542de8d9309a2167400284a3027e11ac7a18f8910a21a5c05185e90b92028468f4169800a128c09f80270e721cdc0d18b8f0b721ec42b885950d0a170c2ed8c4f1a46059e1048c78822f1ce439b81a31ab6357c2dc80c58bb61652000c005094604fc05181a30d1600046ad85b9106215c412b8d1304120a0480440018b8a001434580a3004e16742f488511f123d0c40e80010e7e46ac324400181461714002868b0b3a17a44288f891e86018c01381a320be00043538b8f0b7215c408b8c36810700c400284a3027e028c013873907221cdc1c381a31b06355c5c785b9188e15c42ca846b1a36176c6c3829705022e0c2118b8d09da2e2a018c0270062020a050c027160219cc5ed40898d3e3e2442890ca81070014251813f0146009c6078c070d2211a404180a12195020e60785c90b8e2ffc60f806f204e3f6c22b8b1c806300f487e4005800a00c404485b30106303a044c5b300620014051802707220e1c0628089035e346a062c5b3040e05a468d4031806203140ed8d5e818b00c400280c501061c3a062c031000a009c06282f9092a36740b38685066a36920b3c1671a4617242244167a17a0cac6d085c7089103160188005092a05146a14031800a00c4041c03d00c6112c0414031800a) (ReplayFast.packedGroup 6 0x35bc04480350e721ccc0268d870d1e014c02c865908ca3154411882b01350166101800119f616ac01b8be50e5a1ccc39a85b50c7e362482f84d11052317458f8bcd17a62f543d2825904be0dcc0d9888305aa20341e683631765014e39c8733207a36242688bd0809b35bc0008cfb00e6311c39c87330e6a1a6c8d48583207a11946c480cb09a2303c58f823d009a0a4c0288c768013022401a80010e721ccc00480c71aa600dc10a80531aee1714346805905761a9c23286590b6a07046bd40598002031c10a8d53006e0e441bf825704de20d43f2885121ca10e40658c0a80a7354c00080c70e721ccc34d8053181610e402c82570b0640f42328d7b18aa3e244288c6d00bb1c546be405988721a6c00080c7006e1ce43998149106a11943f186511f6616d42f88d7a80a7032c00083910a360dfc284873300b10026044803500020e4428d837f0a121ccc04e805300121a6c0658059890e05e2004c43100020024681821500ee00e4040807f1a46017463a8c7e80131a5c0008059001207ec1048ceb163643c464981cf1a0d00262e284310b3a000438d87a3163e0024115887d19d501662e284310d2e1ce4399821500e61a9c0b3846510a21f9408282570cb216d402c91352531016601b81c118a5014e01a8089013a10c42ce869700021ce41c8851b06fe14243998053090e09bc32c85830b6a1a6c02c822100ee17148728c7910a230cc26e8c5280ef00046818073189d016603b8c1680a700d41018089013a10c42ce869700021cdc399828900a62fec10a8077182e1a6c1918bd7183601645bf407780022fec10a80370e721ccc2e290e50d4e214423287e5020a095c32c85b50382306a029c0350406022404e8289034a10c42ce86970002088402980770d36340c87288511f1215c484285b50f4501de2188a7c80a700d4101828908621a5c53e8697044200ac218859d0e721ccc34d844f0b8a4394353885110aa11947c487e520a6028c08281b300ee095c07c80530cb216d40d2851b0a22128404884dd1966337c0208ea289bb1ccc02c8a7e891b0d8c7ce444f834a146c39b85110ae249e425085b51b3a113c82b8cb0851310c4000823d051233ac10a8a02851310c42ce869700020e441c38209164a1a6c14b8aff0502340c60b8037014102760008cf30b3e0a241308c3f013a344c0658c0702d310fc01480a0813b0004679828904c230fc04e848d180d02760d2800119e6085434b85710b6a358c0008cf3005210fc2f9885110a621543f2882b20a602742568169194211943cb4289800233cc10a86970512301c21f8029106a1f945bf428987220dfc000828909b3032c137448d80720202144c00119e6085434b8289180e0aec1c8838716be2bc434d822b1abe344c14b8281167d0a260008cf3087e00a45af88350d361f946af88510b8a059a044c203006a000404482890e361702144cd570576355c0008cf3042a356c13185a51aa61a5c284851b090a0e441bf82710e721cdc5ad8b5f12662bc423686ad0b2a138461f900f20a2344c0498c6e8113142428d8485040600d400082890b4612342e084d909ba1a4c04480c70e7e00dc10a8b031069022626e800108620c9c0448d0489bb00041c8837f04e21ce439b8cfb1ade098c234869516ce24d406286ac89b3142428d848500020e441bf82710e721cdc2e1859509b233ec6b7826308d224d226cc1a50b920aec68b8469131d123638d8034864f1a4c2d1803704c644e2144c0011ae633fc6c1821508621c6c6c180010e721cdc2e08d930512170c2e48595034a347a144c00119fe00dc0e042038e3e00d20efc265186506be0fe821317fd016601b8f890fca028c36581b2806b00046858059006a08546c6403580b2219465d80350002342c1bf838d0baa1c746d4830b05be06bc6b584d7148d06be65d80011a1636a416f838d06fe0c2c39c87370b62165426a895e8197018c85340a58b7615c202dc2810c2d016602d8dad0a220e1c1c6851700b235ac0528ce709ce136c4438d2f06820c6c5da8435086e363476f8c22814b01646b5805b1b5a00d40658d8d014a10dc8598c22814b01b402d8dad00b2032c6c685d50e721cdc0d780a50b2906be6b585af1b5213442fe8b1e819700046858d6b006e00d439b87330b8e10d40e08ec91fce36a465d885105f6038c1938041249a123202cc05b00b217540d78ce7026e077a02cc05b1b5a000468585110a2e032c6c6859f00b2485c427881b0406339c2739041110e34ba101c05b019606be0d78c230282077e65d917b0e4106be03690c480b3016c6d680cb1b1a171c01a85110a2e110421d8c231afe018c24a807b092e10ac6d28d991916139c2679105109e34bc40d828900b2077a065c05b006a1ce439b85110a2e16c480b859524e210ac57b84e7014a007c065812b06c613e449040cb89f22484300836b240626cc4c382ab12a5029600f803512360d8c300836b025626444be92030556252a02dc0350686016c06f8d8c80b71eec67380350002342c0658c2321e234bc10185c900b6029421d84351afe35ac24a807b092e36946cc8c8b0c161a1c1448868814b00d40658c2321e234bc0008d0b0406018c2cf84dd10a21f943888da9013a0292065c7bb0276339a01acd4f006a0514611403580c600d2061c03b2061029685d8cba806b)) (q (ReplayFast.packedGroup 6 0x110402e90c5182501762e2843b0882043c00086870c16029402e8bfb092e08645f784cf221e213a052c6870cba06942b885b701121b14000838d06fe0c142f280a5009a014c06386ad01022d3a087c179086a018c8628d328113110404481a5087610d40a4810f02ce15c40b4c5bb0b6a356a0b3cd7b03b2358a0a4c435087606942b881350b761fbc6bd41358f560aea087c43b088202240d28571014a35ec2dd82ba814b0e442e28061070e125c0878fa703f62d0c267885110b602942cc861b098a11940df90a700b102961bf8387097646fc0ca4089834a306c21a80a5180d001602a85e5001200041c8837f071a00140a4823f02ce01740b48179011211045fd8c1b086a301c2dd917b026a05fc1818bf318262fac13b82d704ce2bb20bcc441180505a62208bfe811300041c6837f0d8a0c142f2823f000a0e1c2208bfb05b202243dd833717ee0c44585416780aa17940048001029208fc002837f0e660e340b383050ba6351c0a28c1a82cf002402a80050bca00040a4823f0e662c9c01a8387071a1b1438683391626059c3c6878f16462c64292839d02f23b2a0b3c0550bca00240008149047e1cd40028b29071a0e1c01a870d06722c4c1e686c50e662c940b38795163205a402682b115e105a63998b27073a00d428d856d02d205e644687a91e1505a64108cf90e862abc58e861b24e5059e39a8b290e662c9c02a803506fe1e44591852502ce04e43a08af10c361a7a0b3c5431106222c44788130eba1a2c2b141498012000402a85e51fd104fe09e8cbe810310ec0404105887635ca04ec3151985022660f800117f6300c1c3838d17fe0ce40ff8b4880b70124841405580aa027402d40819a6e0b646bd405b8e6e00d400480810e32000439c839106fe022409f85b10b5a09c400087330292016c08281671a0a33cc21b85d2820b1ccc6a381050ba5059e0b382631ab6364c21b8f1e82cf2bc457682d9086e358a02dc1490002300c5fd805b080e306a0a4c0010292300c1088bfa827f1cdc39c808900020e441bf8387096a1e640d2858d2236181c352878f04e204fc04d814917f504fe488813e82930004109821d19dd02269348088820b34cc21b8c0281470d3489e40a1800202846778d0505b6324a050cffd05b20b7c64e409d80aa02747f780130f3217f4042409d806a1c4c28b851109ce3b7a04dc21103fa343a044c5f721850206000837f071a01de38c830480ab002469d8055028632a202ac055000201dc8ac823a80ef021402ac57d181d002603b8203001200d402a8c0f092e31dc24a8d87000233ec04080291a36032c2e6915b188d015602a80818112043a02acd1b0e361c546c48d8b0d6a173c02a86a3066901560008cfb0b52346c02a8071047a084c0cd8391070e0a5c6c3828120762bfc48987e9086e1f944138d57093a182c62390971b0501de04d8441006a02040008203013601c411e809300121ccc39a8b2700ee2ca204dc0810012080c01a837f0a12125404d806301960fdc2b6819700fe00ec0b5409b87220e1c14b809300020dfc5ff823d182e1a341408b070d5209c402d8aea80f71a343498d91086a01ec6af4093800208541048cea81030024040808987220e1c7d3836304f10206087800880ef128c1fb856d1646178458c405d888217ba028d261102d0096299929e8013002401290c500c60092014c21503fa346a012c009040600d4000802500a2016c0148cfb04c6360a02dc00117f6098c6094029806a080c004802500a2014c34b8001087e017467f859f0052028468f8a7d0bc6221c03785110a2e016c356405d80a610fc110869700021664131805d047a33ac59280930d5a127c631405d80a61ccc03785e30be6214c41584ad0c562f5c59388570919014e39f8d7280a30094000805100a6031c6b98c0b042a167c0148693106a1f9442885eb0b8e0172029c051009a009434b8053093e1ab4512405380a20004026802500ee2fec10a80810bc601bc029408197de00041c88387047a0a545598bfe80a7014c0008bfb042a1a5c13d843b201101de34b80010a22145c21f822115e22d7c11e86ad00de221c2f1805b8ce63e74195832909cd01460288025000233ec6b78d83181e1a542d2821300523fc43ed87df103621743fe82b904f645e423290a11b0e127c2ed8c77036a346c037805280a30094026851b0a12122c02c80511ade360c91c8c4680a30094026805100b210ec50d4059800201640ef8cfe80b3098c1308c4a80a300040638d731816310c10a8693056e185c3ed827b1036014468b806f0bc6014e2468b0080a3015439e4025809a000439c87370e6616dc84b86530cb21a1434d9279047a014401280c7188635dc02d8d16804b0e441c3829700a60824012405380022ffc6758d23251230da012c0010b92014c02c8bfb1a0630cc21f8281004a071a02cc59f04c205a45f5405395e22bac21f8281182d01460008cfb181e311c6c38d1b0e1e0984800404d80020e441bf826f212e1a7a004c20300021cdc044800919f635bc6ab804d04ae014c607843304261f74028805518ee346c24f81a50bc6361c31a868f14f9014e1c8837f00021362026c2030012355c6b7842f04060024026800119f6084c60781fb03fa346c58d8ca900c2355c2698b5d04c2429c623404d840600246ab800119f6) (ReplayFast.packedGroup 6 0x40410f812b05aa0bc447e88e102223234179c0f712bd0bc600f801902a2087c09581a503460bc46868ced198a326418d82df1a9235143868d4c85e306940d182f105ae32f41888ce885e332541888c8c85ab007c00c8151043e04ac009814f05920404471895901ea326409e8c8c843f0e140a881a50032007c0d4821e8593004c00f81a903463f4a163c14f0e660ef47b1421f866e07869248338839f1c140e741c5868a491a068c1e51f89019e2758a1d144a1894513404d809a4ab41eb824b07560e2c10f830305aa2fa2026c04d07ae092c1d58f631e96019c0e283d707560fe410f806704da0c241258ccd0b6a013406885610386078416388ab015a036486f41e184da0c242da874b1ec60b1c307869b0cae194468080b3031d070e14d922505290346033821f07ae0eac1fc80d1038609b46cd41c387ae0eac0688067009a3d347a5824b1e6a24ec17887570086078429f81c281a3019c1eb804d1e960eac7b1824b01a2071679a81c500860b220e1d01f002a433a068c06707ae092c1d5804d01a202ac05882d519e1034610f806704da0c242da80d107ae01347a5824b07560b1c1fc86510b12183c66a88ab1f421c6428940d180ce02641eb824b075633340268f63058e0fe43c48793190219a47ca88ab015a02c486e8d2115462754362861b1fc9019e0268f4d07ae3d2c12583ab1eae09bc0e180671ad2034486740678756092c13783d7009a450c2dc8ccd1ec6404c7ca80671061087e125804d07560f5c10f8d15255a0e5216ac06900de0a5210fc3d7009a0104163906281ff03fc16a821f043a376a16ac0ff1d7208846eb40ff842245a2026c3d707560fe41c6873307221ce40008005060a0c0c026869f04de16d40b081ab09e61c64328833508fa0b5207ec8d91e7223d2026c3ab071a000418183050e720e4439b83d701fa013414d82950dbe403a07ec38d0756000418286c506061ce439983d707f20c9c38c903d0dbe016419a832b01fe03f420381a505e5101e1c8840701ae0a52203c7390e6e0e4480780d705350cd600087390e6e08ec8ed81e90b290cae0788733065640847ed432b95f63494556432787564382191c23b05e71f8448742d5a042115a00ac015001a02da15dcb3b02e90ae63278ca285131cbc29587f684d71f1c8174269902a15ea09ac1350ecd047e264811f09cd097e38286ff0b2908662a784e7092a14142b7420388b60ef429f864f03c202cc2588b7d1efd07fe3278c9e83e3092c05380d108c5077e2a8877f07b61d9a0ecc39b097e082a0e7c5570ec5071e1e381c1872e14cc8f341bf896e42fa0dac5510a6e1d9c09a876882ff40e481541798cf618220b4c26904d60e520b3c58906ba0b142c585810de105263bb8f84827f0eec91486bf1f1618e42ca41358bb213f47c5410f8dee2fc2062c60f018904162ff872081e71e3430086b0813b152c04e40c38f8a220c052c8431682026430d8836813b0f4c3e8888f16f61d74060865d17d902261c6873306fe000418186e0810316b4079407b808a06ac20d85bb0ead01ce1d585ec80bb0d747e24055895e027468740538002352c68382d91b4d013602087b4805700fc20a4009a22e0cec0f840058056002400281a50ae216ec02a85e50e4e00240158005034a15c42dd8001071a0dfc18285b7110e013428887330e6a145c37187bb00a62e8c5d286fd04f22d8c63e8ad9168e148c3fc83a7110603041b98b9d22662e7c65c8ba080a71eec0d285710b7601bc050804900a6017466f82d9198d017609e813b00fe300a029c001027e33ba01ac0e321ad00ae026800500aa0024000803500561a3434b8d03092a031a015c00119de087c679806f034a15c42f98851109e3e244318053004600ac03f8bfa80a70004679859705e61e8c2da8cff21de031c24a84971a06318c2e28664806b00140268055001200d439c873500a634cc10a805d00e601ec342868d0e02350a03dcd33010202246a1807b18c230ea044cd3300020e4428d837f0a121a8c34d8d371a7e09c4242826308d22d6a03dc2151a8601ec2e286a9064e34fa040c2150e721cd43808b871a860a0c2e28c6118d644d461d4073842a0e441c38fa71a6e1a5c0398c3b00f619cc53e407b9a864a642e2913480bb179400082431405014e0028887009a069402a85e50012000439c8511070e1ccc39a85170432014c12190bd16022c9c594920f0dfa2b24393852321e6220c5868c51163d014e02a8219000a06942b88597110e01342f28009006a014c02e8037010206cc3f288511fce17cc2e280890dbe01ea044cd9d0d2e12546bd408180aa08640268009000a06942b885e500a60174443803505a601ec39387bb027a337a03dc219226e16d428885170e1a139c0618cad196e171c193405d843200041c8837f070e358c2da816904c61a4c1388af116be1b7c8df8b4706a62d52029c6c51da21c9c3dd813d1995013600281a500aa1794004803500020e441bf8387071a02243628305021e013415d84950ae2125c2e086a9088210d46038cf3026a31bc16c8fa700f60a0c5b8404d806a002402a80050876110404486c500020e341bf8305034a17942b888870b6e0174052810500a6031c6bb8081009a1a4c3938b4f0dfa19cc13c410580de12548628c16814b364424a810480bb06942b885b700de))) (q (q (ReplayFast.packedGroup 6 0x3a4204dc28305023902049c07700520f547cf88b080ef00a41ec88fd0d96241202cc3f10051014e03e802907ae0f541ed83d9077e24e44db890912ea254c02a8962806b1b143c28c3d0026007401483770ea614ec05e8521003e04241eb83d507b60f641df8053006a259c4bd890d12ae265c47a89a5073e0b040a6824702be027c07d87c51852203201ac01f0026042402c88fd12b22574470809f006a4a9202cc731073e0164481890511fe23ec46c815f0582091c81f4059873e1cc40a6805911d225444b78993048e1f3202cc14d073e1cc40d18059128625b4471824702be027c07d87c50a52385a02cc14d073e1cc40d182c100aa237c4a7919101f6027c3e291af1c2d0156160814d0e6248dc3e98f2680a700a41ea83db07b224fc49688f9125e24dc46e9191006b3fcc3e2402984ca00a41b5803500a60154487405384ca00d403b807d00520dac1b0805300ab06940d1838480a71cb439987350346245449389291242245c1d1852505820f345f38d0b04b2098c406909e806b0fdc014c07700fa09941bf87330e6a16442c383f90f1e194c01a802923b60c8c4938929124224942a1862708b21a5c6c140358b22161c3998653000a069400981a90e321c4c30283390126016404d8915122e0284029803500a9026e15788ce812706940d1892d121e24bc1a3809b19dd01de132837f0352068c049836700ee0fe21c2cd2f03fa342a049c265005222941b291da805306940d18093005233ea132c1a7035209941d8838a84cb101c132893d075e23741d5892d23f224da191c1a503460c8a132c40707ea0ebc1c2843104c910ce4bc862712ed09960d182650d8d10c6009928c880f069c0d4838b816a0e521c2c04f1ec60ebc1d5889d11a222bc299916f168102d60098019003a053c05a802e8683069c0d483ad250649ec1ca43378c9e0eec94141e186c20782188c1a50032007c0d4812d211a04c2124c54f049107860d28019003e06a41ea81e10621087e3e38885014906be0ab818c829305b40c6407d915e007c0098149031604040c88019043e0d0c1f7836b07e60d8403e889d01ea06bc493891f0802245a0d7c1a5034e06a40d19223072a06bc649421f803e004c0808019066a01f41a088e911b6087c19b43418026006419a807d01ea229419bc1a503460d5436981fd1cb50cd60d280130032068c85591da864f14cc422431789861eb2188c1a5035211c2143c7770c3905260a488c2842f03d410b425d8a9e1faa124c78d0fd505260c88587034a004c00f859303521b84083825d050e063418b831107be052418988d10a560924470896112ce40bc2a387c503b2223c1a191ed23850926365824911390c460c8825d050e063418b8327066a0e7436588e112b240bc188918c866b06444684327864e259447981c512f10c9e1938d2511c10c9e1938d2511c50c9e1a9831b858246d218bc95b11ce26242768983062625a41888400862706940d483df024e1bf41a0428784ba004c00f81070b0e164c0c886e1030e22bc14388b485e70d8c16ac6050e4d0a1e46886cb050e0b5448682dd878e09f216ac1a51cba006400f8777021e04ac47f8e4f022a0c6c48386f51cfd0a1e1e2827d85e2314212ec0f9115d09260d28e5d034639641a98e6906c607f449381c71251087e07b80f911c106463c18537118613dc0df88ba82fb12f42b74159877609ba046c10d2299022610f81a703460b2416a808911c202344ad83c102b23d8c3998cef12ca14cc013929f0c3602641338277125905660ac8089059202344ad88e105aa007c009810107ce259c39883e312820f041cd814b034a05f40c0895f01ee40bc72d8e4b1c721f1418b921882b30b2404488e105aa007c0098101003204ac47e811105e6392a046c2c90112238416a801f0026040410f81a7003206a4046839507b204ac47e811107e23a62046c2f31939022616a801f00260b24080821f011202340ac88e70322353c7b141918582069400c801f03460efc1ec83d707b604ac46c88df11ea05340888f270e62392c7468e830fa60b7491d4159811a022416a801f00260b24080821f034a069c00c81a91a9e0e540ac88f507ce0f9409588d911be044474681d711b60aac8ed860111e105661cb913d11b206941f1818111be23a407c8e5b04fe38e2046c0f5003e004c164810105aa39ac044c2c105aa007c00982c90202087c0d281a70352068c0448395077e0644189814b01ea0e8464d8e531cb60c9c13e832b038e082c27d852d102a205c447880d0f8e20043ad875d02b2491437282870c1a097404685a90d9a21c4124427d864e069407a8e5b19360e840a582c107e209f43e2919112fd09f61f883bf0fa22034793890107c609f44a34327877e0c9c19583f113150cae1d091e6864f149c29989b70f0626f20c8c3db03210c4e16088e9236a23cc3c184f511dd0bc644687a90af502262c38593011202820c8c3e70eee064216ac01f0592087c00c82f1025604c418883d91ec60c4c1a482d48627007c0098101034a325c18984e5196d0c461a4834d12b50bc600f80130592040410f81a5034e06a41788311072a0efc1a4834d12b60f5c1ec83db128223f44b381110a963c9c72487d70626225c140875e8623325c1888c8e85e30d2416482d585e6238210fc0130032007c0a8814f0592) (ReplayFast.packedGroup 6 0xfa4050834307d602e40c8889d07724a0c137861b0166234400f88830b22161c32880bd06860d5c1a683351252245c8cd807d11ed02e6050834307d2055c02982c701722342163c3e906a6040a029c1a300a502861f481a30142055c1638053877615e402942c78142055c1f48035806a065a050c3e90b22161c0d381a3032222741dc928304de02cc32880a10b22161c1f48191113a0ee494181a7034609bc0598651017a186c1ee83e3058e0bd41ce88d0858f242c48188ff091e14bc95088168323227416383e303210bee1f2839485eb0694913827d102e265c4de88850a5e48fa03ec1a71cf9007e0098019003e06a40d1801d0e8648fc36285250a5e0c1403e899484fb09f491342c9982a2dea132c2c120450866298929e83fb1b4c0fe82131bc506661a282c1248906061eb834081b7006400e818101b506460c8819482b30f1c1e1895680a7004c00e815900a60cdc05b4159834e068c0cc815900a506660d381a3076209bc014410392b6016644e839b00b2149c08189a112ca13a44d5826523cd040e08184f512bd040e8fc852706560f141e0890512de13bc189899880b300d444e89b512c647e44ce403591a2227403e805905920ecc1bb82d3006a068c10c829d020624fc17d835700ee0662081c89d006a016403e82c90766040c10cc3e90f1a014a081c2f707d21534156805300ee2f8c48e405986121b8c01a889d067201f41ae83430026007c08180590d8a0bd438d8d25067a08641b84309861200d444e8323067108662a68019003e0a1c3b1812b04310c8e03e83430736004c00f810300b21b1417a871b021236ac6d683bf1ec5016603e81a903460c2c1bb826300fa0da4191878d00b109961e283c70782242c4de826512f10ce61a1889d073601f41ae897907820fb41a3889c86130d0c01a889d00fa0da437a87150e220c2402cc533068615341cd8013003e0c8c5f1810300b20ce41e381d9021213544c982f7126d0ce64cb82f7127d0c8e19189bb056624a2191c343078e0cf410580b50766205c442899f106624da184c9a10a5a03dc05a81d9078226f4384897884c71ddc14e4199922a243c05cc3b3064501660d481a3218100d605c80590aa22274009801f0352068c03e877706720dfc1c28767006a0d0c388810306160ecc1cd838b0562066447c4035913a01643bb855121320ce405c837f00fa0b241d9826307360fa4009801f0346040c18486c507160ac401a8108871726a4276899e870b0ddc03e87770aa2426413182c906860e6c009801f0352068c081918706150dfe02c87770b361ddc03e8013003e06a40d182c902060c2c3888eac867301644a4805907ce164c1f4807d0e6a161c2c681a902a2332402940b980fa0fa402c8339076602e40c6433980b20ce449e4347902e1f1c81789a081a30d6c068433985620a8c4dc828112a9016603e805906860b241d9807706ae2292191c1a903460c4618281db0605016603e858d0b260164385835d05920ecc19181a3113a01f446882fb878e0e6c299833880b301f41888369003e006417d8131113a06940d1834707660dfc4bc89ab137a249c374811500b10dfe03e88d5067b0f1c19e437181ee26921a3c07d05f622744638323078e0e6c1f68815111e1f2c458433d873606a40d1853302121c1c0ec431180fa0bec44e839b03460b241d98311135625cc4d7853307820ce6084912f03b10c461888323927e0ab403b892886230f1c1cd81a307da205440b888f0f8e1f2c4bc892f004e210c13384330f1a3af217dc1a506ba0c4419e42e389360a0e20e800485031544338427d902a1f44447809284d71e345f1417f873a32ac3a2416b84fa0dc48da41099e8a0fb205cc151021102d61cd817e81272dec89591e080ef05ac0498343005202d445a807705ea02e444e818d02122354105881704d6230a05cc09300ee0d6c45888a9005222d40b586c5017223442478815102e1f4444292a709f614947f18281114102e601488b5012601dc0b582f505f6004c00e80b9058d01de03e80768503061c465426587be06940d481271871098e1e283c111fd066691388170f8e22148178937078a30948178993014a26820b5c09306d201f41b18343005222bc4588197058205ac46891b5118505ae61e878100a502e629f816b033202e212cc41d09990666937805307c636543c3819482bf0ed484041098e6a0f9c7b140bd87ca02860d281a7157d024e93491db0052004c00c807f0c06014a044c53f0aed014e45a88a90562233a01ac931069a24ba014c03506ce014c014837707aa02240c58077918613d446540599d1207f4747405380520f54458403580520f64450803500520f6c46a4035806a00a41eb805300b222a415088a480b30dac19a405392560f541eb894312821cc40a6811100a601563e9914c80a70f541eb894306920b041cf83bf10020b8c3fa403580520f5c1ea83db07b20efc01a8053127a26f44b2890b12f201544aa405380a600a41eb83d507b60efc3978077029a151402c8967127e25ec4ab83a3048e0b043fa87d31fc5016603b805900520f5c049894107aa0f5c4a183d90032007c095811106920fbc74c409380a601dc2a2805900520f541ec83bf0332006400f80930eb6478435a85cb0cc622bc364812b0142226c40884ef24fd02860d282810222)) (q (ReplayFast.packedGroup 6 0x205408c87d1101a023c5bd44f5a2fe2a6c1558a37056628247628a5b01460e5c239c1e31491023e04784f483af0ee40eb8a9d08e6149e1448a9b03e70aac51b41d782da149c524810f0eee296c0978111069a3a641b48a0902661bcc51b81f303ad149e1ce872f078a05b40878a5b068a0b0491388150fa2201c088831d02e60a140ea80c123ee49b2291c18713a5144e0c58a988a231f4c4498c05229a1b8c086881e8a03062454c44fd8f1e475a27cc39b1e1513d63cf87bc89e716ec20944eb8dfa207a184c39b0236152415d426384c60c24466416b86a605aa092c559024a060a178c2f1247d02be7a88198815302a40578020861313d4462407b877a14fc03d8089009207d420d85b7061113a6213807e89c30b146c040c3813a030a26ec5370491136622d853502a2153c5b180d917da19fc94a84df09a7001428f44d18f061e6a267c77b0aa219bc75684bb1576177c8f844bf8a620caa131c263118a13dc45e44b1882a104c006929087ff133400b842a85130f9400c4263896e0a2445182630aa6234c1fec5370f0615ba179c2c51e79098e46282891146061c44f8533029612c413188d7078e1cbc1ff83fd01ee40bc05a8d250f8a0d5c1a686c5101e229c45982f30dfa151c46442638512228c1f388c509da098c46444b1916e062414488a2895f0ef400c4289851214dc3c181be851312dc20e84af0512234c26788c90e5e05341ff83fd0a92044c27689a711d614cc40784b10f8a0f2c08784be899f1cbc29c818b0ade15042a889a7136226342958113078a12c2257c41d0512234c397814d07fe0ff42a584af0226266c295880f0f8a2ff447684c58a7206fa257c54b07a60a24469872f095e12c225fc8e517fa25c2258c14d07fe0ff428087d902e90a26144841d135a13b44d142898eee0a242a588d685131e443bb84b1029a12fc1fe83ff0512231225fc3c50fa6205c0ba813d096912c64c6814d07fe0ff425883d30fa62ae420e8984896b0e7491344b185122602257c521037d05f629a817c895b18945a0449d8aa21ddc2b7448d82c2490c083438b8716060a1bcc24b06f20b2c13887611ec112161ee81e5052e09f41c483431b0111f63e8888f059111ce322876f23f911c60db8f9088cb31a47d8820c88c701a47e344618a6e1d5a0d8c041036102e62fb81b71e6a02e443f824f0db2081222cc20704263ac20e8c04703a1113e16091ca88971ddc41f4439887203d407c8ac488732b0407b8b9e85bf0b7c0d9cef5036503362cf82150bd5004e00980cc806b004c01a40c5802603120bcc01302f1097e009825e827f004c09f4019802600620b3c01302cd055600981548867004c36a443180261e6207ec01301f9101e00986bc87f7004c68e43ef80263fe208ec01302390fae00986f887c3004c31b41038026040a1dfc01320250e960098cb48723004c7df40598026016206bc01301ad033e00980ce8717004c68040bd802602f21c2c0130ae50dfe009863486e3004c3344347802619aa092c01302490d06009920684af004c3194211802611ca102c0130b290086009802080531aec3a940138052004a03bc20504223752009c07700260ab445a4077914a095c03b40298052095e12b8012867b04440ebc1d71d210ce62a6826a866f06ec63e4335873a028a192c6b10c1e1aca069c78321b1033606980cd004204745fc4323848200f411d431786660cbc1ca400b80ae022c00541b580de06d2189cfaf04910c261de928a85eb16bc2d6874e858f00440068130853b0ca419280ee84ff04346ba41c387ba0e2416681c2826b0f7409a410386ba040a12ac78d062d04163c6810482d300040b441e1872e2182065c44b019506d6000906083531a6492a411f8ab2047a0d3c3ad22e506961ea883a80a70e0c029410f8eee043a0d1c1a50ae1064631d8cae83030e9488c415982a6095209ad11b21c5040e1ee90f281fb199c23040db872e206205ec35d1c6d02e62d68f9881430f2c794409b8776157a02cc3e10ce9014e1c88d10806b155c1d883db0ee604d4412401f87b61de414e40198ee206d2009c8a90b2216340d281a70352007c00983ad2506186c02780350032191403e868307e222b406d801d8136391c13f8ee280330eb49418019003a014c0c281e080a7062c0c288ad11622344450861b02220f2446585250a8a05d43e988af110a0e8c3a3401d875a069c0d1826f003202cc0d481a3003a0d9c94b4035834e06a439a83db0729006646881a703460eb413780992506186c3fd889c802722a40d381a300264a0c79a83bb0772040c02c8989017a239a009c01f115222d401a83bf0142186c3228647115a0694009801903460a9c46888c1114a0e74297874700a622343d483ed068601fc11c4035806a028645682ab119d01f63999220806b186c32286471182013c0d381a900fa0e541dc803480fb1cd40028159115a014e15388d1114a0e7429786030e8e476c4468343194d007e00f88a9034e068c03e815700a602844c480b90f9e22345a0861b1e6a256c05ed1f912fd02e629981a70346210c63480991eaa256a050c1a51062127c1fd40538e660604029407d915201f43998181032101f645481a5034e068c03e83d7106206041d683fb0e6a192413785910b0e069433980d90ca202cc07e407d916a007e45481a70346) (q (ReplayFast.packedGroup 6 0x19747cb40fd80aa27bc0eb8a211e8228dc85c8a99097603f41e390b91532224c3ae865d054e03cc50441d785622a6c17b8a8500aa27bc2ae914682cb01544f790b90a0104e602a894913dd046667a81f281fb1f1c5fe8a8e80ab01540b28a9880ab046407e813900aa08440eb8a6a82330464535813901fa0eec02a857922fe149a0a4c6f3027d04660b6805501fa08440c740fd8232151454c8055029229ac07e8a9b055628dc0d6c777026503f608c8545153204e402a877b09763ab433786ed0de60dfc07e85f90d55052608c8545153204e402a877f02660522052c3a90149052651b81df0efe0f6c0b6810f08ce0c3452d8765067a282208cca9d027201540b28a990232075c0c58a6a8233046454d89d3075205243e980a58f8e221437d80a51509052602a810f1fc6296a08cc119029105960b6856102ca06520c9c2ab153505960b2877900a9059602a816503262a6c0d682ab14d506b629481390772064c54d805507b60aa41fc836b1411064e08c84a882cb04cc51b414d85622a6a09cca21027229ac02a82b115361dd40a68a37026601520a6c13914d60a8c51041399442015408c8a9b054a469451b41238efe04ca08cc77d00a9024e1e98731029a1f4444783191019023e1d582c51802144202aca9f011e28dc1e98731029a11f40498a490246288415282a305422a6c5358a0902722a741d8878906be296c160923702320152091c12314d6023c51b8a9f08fa20540498a4907a615ea091c0931492023c51b8a9f08fa1f140b28a9d03262a6c3308122832719143c491fd0a82274a0b2c0931492023c51b8a9f08fa04e64418c51151d024e0478a37153e11f43e2809314420a941518a9b14d604e454e92af150a315c75f89d2827305744e9818b21722a62049c08f146e2a7c0498e4515360aac3308a6b024735d408cd1d90245024e0478a37153e2a740498a9b05520aac3308a0914d635d408681190247044452d411986ca0b142b2881f0e1a3192049c08f146e2a7c23e8883102a0f4c04989d324c62a14297811914d60e7415383ed247e3b2c50483431a61046654f808f146e498c542847d107a152c1b3818b1532158c25184a514f21e3c3d985ff0d663cbc35885d906fd024e1d9808f146e2a7c23e88830f8a210c8068b4110420264078861b0d8a09d46cf838914120c1c153836714d5023e54f8119024628840478a9b05620abc53585871411023e0478a49024628841cf8093027229ac1568a09090a296c1a2827d03d20d0209cca4914420ef40b687890b0e28248ea81ad23b2296c09781111d15048e0478a490126177454d858b0572144a047c093011e28840918a9b056217a453541239d7e024a047c7330126053c7a6804d14b629ac75f8a9b069a023a08cca9f01262a740c98a21074e046454d82b1055e29ac50483af07ae059452d81231106395409c85728233288413d809307c229ac1568a09074e0464242c54b07a60d8c2428d810cba0e243ae8ab1112e03043eb8b7a87c30ebc524878f23ae45cc52d8343058246d4547427b812609ec54d82b114d614ec289427b844629ac156827b14110e8e162835b1b0109ee1118a6b074e0da4270811883272a7454f8093032629241d1827b1536149453583e1011e0d1452d452584960f5c6b088830df62a142b8818b0a4a2a6213dca9d153e064c52483a3012609ec535811907c3092c1e983dd1d8a3584504881506a20fb213dc55f0a25064e0268a6b073a024c0a780bd0233028c52d409393a615dc535839b04f62a740c98a490afa288415882ad02322a6c5048a850ab21f44447809303d2079452d812306ee1e041f0457d84f62a742be858d0f022a6a2c6c193149215dc2c5ca6b011e0acc1a28a091d8a296a2bec27b153a064c524857714d6274c3cd8a850a622a3c07d919103b21f141a183450af9064e13d8a9d0aee05b40c9411987a6309462b809f02320d0c3e2857da336296a0c9c1e3032509ee4e9857714d60e6c2a583d30afa2884125827b149222643ae865d0b163da47a483770416358440a458b87a61f4c40b8b7b07da03041a2829b07ba296a2bec9d30aee29ac1cd83d30e620534156815d14121f44447809303ca296c6a083191682096c406427b8736152c1e983b304f63da450488930fa6205c3ad914d07da1b8c08683430696455452d457793a615dc54e857d13a629242c38a0907621e148eb82e114b5161e1eb87b08afb274c2bb8a9d07620f5c1b383f90f1615e62948a988aef0f5c1d49199144205740918a5b06c2466a0aec5330f8a220c0ae8b408ae71e4454c44a98ac243e215cc3d70a96092c15c8d61150a20f4254457187ae092c6518d610c36427a2afc52507460f5c2a5824b1ac220f444185630e8e128c30d86730d5d15663e28541a3222a3a29dc04d144204e444188850fa214447938a5a8a5305b486f44f58a5a2a3a026c367009909ee1d9824b1d8a06dc7ab8a5b18fa026430d87fb153a193c542811914d60d9402641198a620f4c10c8b6d2509023e13d83c505660ac45048a211d8a092c52d808f149206dc7ab809902320ecc63e89d30c3608640138a850c9e2a7208cc2b11442092c1598a0904f63b1452d808f14923d5c2a580b3150a028c7f1839d0fa22a7441e84f509522a62047c54b0e620f140a683970582449491382bb0cbe) (ReplayFast.packedGroup 6 0x224c3e982c883333c9c8be819885df044c6ba424390da1b320e9c3bd0a7e473c0e941a18f020bba064c0c90f820c620a4c5fd0376090a02ac76d00a9042e1d486cb23223dac67c40558d7e0eec379805502920e040d0810b0b3e1d420d0c5050c720e243a683850d85067e0cf81a1101915de33086a08a83118c25044e187ba07941b1834724190bb690884b483b7138464841298bf2190435940d5836e3d5c2a081db10bd01f606a874480e70e649514029836201ca008c083188216d43c583b10a6e1ccc1eb824b034e0a7c03e802903160bb41c483bf106204a40f482d1002248042bb4491892242522e0cefd086e37f22d3c67f0bc613be24b8298876f1ddc8fa433d8dea112a0e4c3b303910c161ed87790c410b7e2d482de826b19cc09a42ef876e1b744a6835d058a18f431887c3068e0cf208ec3b302a20f7c1ae82c5237a45941828d551aa20bbc1a3811c89c31f5c44b90f487270aac55341a5822a0692166c9d118ae287a12dc115022627920e4c1b710e5047608e8c8882cf13bc27041299f2a20c416681ef0711024e0ae839d1a82024c12d8b40824302f41c985a682071bf41ee814f076a0d740b382c519fa1704094907f040a0484081908f03920084182825105dd05961e281648bcb1e1432d45e189ca1c822ebc34d14bd049e093862c8ba70d948b945cd8cda43da2e4c2530409171e568862b15d1170e4df809f13bd046600081188b830d748aa45a786ba05522d2ca27142e285418d8a1e806b14fc01a45a38c4a18a456945a18c4a18a45a9459f8dae08122cec2a5145116464ed809f14510af61dc82bc812f406c04b430987960c2205cc369017115861fb80fe8ab7419c2c8453d8d2a158217ec3a10a790bbe17e82ee870b1db41c2414d8f1e053202ac55b00a9166e3c6905889c3138400c4599888e3f7a2cbc24b156106d661381b481a30f74068416787ba059a084c39b02110aee1e282ba8b2b153c55d41558766055206ec2a31449002e06e800a8b27027c50c448f891e297a1f3c0391fb9074e0e980470086022201cc03907cd164681a80c48b1b08ec8a982408b171c5427341198496046214fc04f053e4ab2170c2e1141d161e01e803b10be3e822bfc0a702c247922bec703241914467da8c1d04e10af667080b305790b6616c882c823307b408c885907290b3612583ad0a210a7e30d829e82330b340f781188257411400a812a8a233df428882708af3175c303412ba3fe04aa222c737090e1922070c44501c237c22bbc24b075a46b47be45738b0244322b8c1cd0ca1158e2b08f130d1a3c722b0c6890d263c522afc205093e06422acd04904e5151630885548a8721ec28f4541836e34247ab42099bca08246fe42bd84de0af413ac2750b7209ba094c1ed025242da04bc021014e025a274c41d09d114f616080f5245d14ee22084351be503f61b480fc839f19ec0e74529802e3e6a293c6df0bf21caa292d045017d148e2fe921a8a2744a413945118086407a280ca4114d2272c8fc8a7089eb13d454b44fd939a29dc8c88a4289eb276c52891f91555033e06783a48803054c85a4277a18e09da1fcc34508010e961fc80ab00410d4624089d101ea291a17dc73504960bea185c30b19c10d2e1a583a513f90d2e1a8834b147d0c2e29e80b308b60c2a26bcf191e2e39c477e84d70b4e1ad416f44e1883a4972179c35d05e5130e5348a7118a22902254c50522a1121e326863b04090fe61fc80208617121c3dc848a86070c2c388830285df000417743d1878e0f445b944a5884a04fa1c5c3e30715121674c813b1be111ce26384e688e31324141851e87f3406c22f433184960cc21f3c03b01110f8626386c286630ee419840ad872e462a053c0a701590f0e031920886370d2418d43a5868a27fa00bc017001a041a1c2c6bf07090e7e8908020815b02b401041498eda05221c8c6ed07490e26325863904090c86190889486f31e3482340f38ce612ec079433d8c021c8a195c52b247d0c462d086d110e20c42131c7371f95002e131800a8633098c2bf431184c62042126c263108d0476126811c857320dc8dd8faa85430eb427e427d8a561b2c91a427b89861122106c3cb022207ce07b8b4483af14d425e849c834b0f24106419387b21e3c3104165869a3302047c359011d05363238fe08273207c81b81a482330dfc1bc40fd8c0211c4394409ba47a3f8a02ac76d0d7e1d9c37683908033006409c8055013628da02aca9b00320594535805513de33d40f9409b82ca29ac00c81390325006602a89ef00322a7c2a18a9901362a740c389d302ca29ac1e384fb065611ca04dca9f0136274c0b28a6b078e03f41a1816514d6075c51081c706ae0d345248a0914b602961d981b7058a0c4204dc019153e150c54c8055030e27ba00cc05513de42e454c80a50a6e06245358119153e1dc404d8a21029a01544f790b9153202940c48a6b02322a7c1f38019076e29241a9818713a60a0451b83c301f9046602a89ef21722a6408c852283e70ac45104119814a42e454c805513de062453583c703c6292427a832a814b01544f790b91532148c54e90b91532059453581d71442029454f81f31536015408c89ee83e70a0451b83c3021e296c1a680fd816a2a3a052c0fd15360f1c0eb8a2121722a6402a89ef014a224c638875d146e))))) (q (q (q (ReplayFast.packedGroup 6 0x354432d409b80b20c544f9407d868a0b040c0405980b2045c00c807d03c229ba03ec1170032152402c867300fa2aa40ef86e30136043c52f407d822e006403e8aa700b20f4c08e832713ad04760c58672822f19cc08b8a6f0816047452f81110796045c537807d154e0164339853301ea11945a286e30a96077c554411d822e29bc33987910239041e2648106823b045c537867300fa2a9c02c86fd06c2062c392821713ad045e03e8aa700b205ac549407d823a29bc02c816d0ce606340a783bd024600643c192b30dae2a4c08b86c50db603e403e8aa90332297c37e82890faa2dec09f81cf0182070a144c16d023a06341de812300320164537867325661b1454980f900fa2aa40cc8a5f0dfa1b6c36b814f06a6200c92282bf039f1ccc09f83dd19b20e540f7824b243a117209fc6730f0629bc29b8a39056a0a9c09f8a0d06c6494203ec16d023a063433983bd024600649598783022e1b5c5378289147201f41614123823a29bc0f08058823b19cc205867304222aa42a583b10f16016454991910f8a1f447f191d714bd01f63398771039e0e2202cca4d00b229bc33981e3154e048c162810f06ba0474554810d0226006437e90b722aa2c0451c8a93183214ac03e8ecb247e2054362809d18ca019a091ca5f024619cc19a8aa90eee33f419e86f5068e0da41768512868f0cd4554834714190cd633981e3154e016419a8a6e868f01645378673076e0a9c51c41238ce6078c553805914de0e7400c8549022604740b28a5e823b0164537835d02390166091805915520f4c2a58673068e0f3c205c18b13ad0f3e33981e3154e2d1407b8a92868f04440898a5f09d60062091c10d00b22aa48a687d30f8e19cc0f18aa7031617b208ec11d155245343e888150fa6221403e8019012713b4549407d87d20b1433981e3154e024c1ce84b513ae0d5c0818a0d15260ad4295807c823b043c3394059862a27cc339877f0316275c1088aa70756048c51c83cf023a297c20582c506b200642a48113168a03c402c411d862a27cc339818b13ae0844553811d0fa61f1c2f54123824619ca18ac1890ce50bb639285af02f1047664884da8127434c5378093011e04741e9854b0fa61f5c442889710421d6c36286e306ce1c9208ecf2714bd024e33980930eee2aa2049c6730f222a4c8fc8a4d14de0474512845d056a024c1d18a5e823b0ecc08e84b505da205423e8a38823b0f4c2a583431ab2224c3e982c90eb6453451c83150242297a02ec35b058a0f7c0a883b3023a35546a886d9068e0174664451386d21ca225ed2670a25002e0a58625001512b625e83fc82eb186c0ba43af85a2147a1c7c45b0966153c2ad84a0863714d487342e785ce05140a18dbe85cf37340a08e4a8403168c567862715cd06162e38ae482ef019c620866f0a4618a433941479a9a0514610404f805e21641c7837d009e186c5fa4035830a0ebc33581670c820f2c16081770c7214fc08883490f0a19b43a980f90d8a00d40dc854b1e4e051c04d87d30faa1b8c27b8801101202dc173831d1eee08042194035806a067e276801882ef059c320831b0cd905d61a482c10d962222016c62503b9002e1d484ad03ba1fec441802d0fa2067c0ba800b02ed158e2b9876a8a7b14f42b1868f0d2e3c8a33dceaf040e376a33ac22b0f6d07ce2a4811303e5059e0b38a5c8ce7059c550467182ce29b2337c167150d19b60b38a908cd7059c4f8464182ce292a291c167144512ae0b389d48867059c505427182ce12aa0dcc167154902de0b38a7a8087010c90580b70cd2165c1dc81b88087010c1ee83b90496053c131920b03ca0d8c29183be8087165c02181b9875a046606c818c816f19cc9054025878e0092021c5970122092c0dc811904e2010c05b41198c36190402781188373482c2cb81e50496024400a9201203e46cc21981b921f616b411e4669849648547b042b98f3a012415c46678e0a19f214dc37100a60a6a332c5ad21f5198e25b88868cb71cdc39c820481bf037c8cb8eca8cb3496c1a78a528ca70aa41538a6e87231ddc1c8864e8c7714dc31d464f87ca1efa1c8c39123d519361bb913e811b1f44046464b82ce2d3231fc3b92036029c1374393872628ea227ca4114e229a42278a528c7b153c28f463b8f0604fa31cc1671545093622d909284870934121411984960f74131837104960f741318f6d03de04641bf82708c6f3edc5294635855629a2319c66105dd18c6549862d8562287a26dc01f0031083e26d8dcb1d0e083c740462b8ce632122d4c05f02590f461e88b8107922ec2270cfeb059d0166847805886431ba4190444f8a56113a246c58509c10b4607682d085bf123404341b38b5206ca019c03305bd187671a80c6842b26fc8fc89e2842708541098dfc873f02a41cf4619813e285a30bc591151902b63e58f3101591836029861886430c843e542cd859a2a0a044d14f0111182624a82988c07092c15e41bd837a3e3a2fcc41d0031174e694925888bf0eac2e9425184a2117a2f8c5850b021c2a2bbc091004111e631383a70aed068672281a08013002423c45ef875a0d7a02ec1eb00b90b4636082d08bdb275c2f5cbfd152517a61588a128b83109c054453b8bd214ec2e045e9885e10ec21e8df48bb3012420b459f80da04b21c2c5b524650c662ec82048593) (ReplayFast.packedGroup 6 0x27a402e81091ea61d640b38a4301462954081809a82cf035416e8a7681ab042453f40a586b6029202ec10914fe01740b58a7680bb290c06a8059016e0fa402e831303460bcc3ac8a55069a059a02eca43016e00642a3818113d205ec0a8810914fe001445c807314aa3d3402e8a31054e280a0c0c759013602da084c0b7030202dc01a84d11eb903561598a03021206844e680d5016e3dc426c89e881ab06e40e087c5102a220c1588ff514fe286c1a18843201a208404c82db01a9070604e80b6837302dc15884d11435068608480b709660c2c7a34109821206820d1c187016d068634283c714fe29d41ce86fb111a3dc47ae87a900860fb41a68a5481ab03545214109830202da039c34d078e0e740e080b5004e04240688311224901461e3807300a106060d1818713d20f1c0d0839706a60fb440a87d1006a2ae400c84250c763d72069c0d3139a078c0dc8bbf173e2f340418531030106e64e681a1031a14b404181818d8a0b940c040d3831229940d18a810f06034a0d1c9cd078e068425f8353016a2f320b6c18b087104c600c84ed14ed026e0b68a8107a6006455c87d7112e06e41a1834d06ae29540d18131180a1b8c04d8a030f1a08e20dcc3d315721f4440a84b5034729fc0d0c1e3148501ce1a18373054601cc4418a55233628c20cbc5050a1906562318aca824b104c93381248267170c4f540398696196450040358e761a1401c84dd006900e626e803881130a8c5184039a3b2065c09986450072148c21982ad0ce100e60d081330c8a02241a081d306c607ac01c41338eaa47640cb81330f022102099c73b0d0a137401a91d9032e176c1a040dd8a1606b451840d3939a10240998055096606540f180dd0556034a06ec2a3168d034e29b810f14aa068c06987531d0a1a7406e41a38d8a0b940e2853117990656108819500aa2d520cac10f14aa08440f18b9905820f2429b824709fe0bf436280d30ea63a1434e82a5178104ce0998a308303476452a4155a2524aa2098c9e9003200141ce86850c5e07841a18f5d1ee2055452141258db6034a057c131083a02ba074c6110801036e1e38050815f04c4091910509c602bc09884df0a760ca406d9045184e1054002833481b7441427180af026214ec194806b0bc607dc7ce80d9030e136406d8125009212f4933885703020da41a882be81b713648bc40af8262048c05780db0312299206dc32901d2061c1a18166815f04340ea8329026203a403585e303ee02bc5dc836906d62e9406d8bc4815f048c55b834303020da41b580af15b62eb45db854b057502be1a180af063a202c3eb914d13d102be1b782c115b202bc5cc417b830e27320b3ca8114aa29dc4e683cd016903a6194827902620ca4074806b0aae199c1b481f681d304c40b3855706520f6c425873500d60fdc1f991e90ece382c146867701d23cfc12f8395208a11420b3c13102ce06547d7849c82cf0a1c0914131865209e409881330e2a1f9a098c1670a9e0ff488284e3110e115c0b38329026206fc57b82c7204a469c2f8872082630ca413c816700d6013c0d18253220a138c4438457037205ec2f190e906860fdc098812f030e1c5438d8369059e0814207920104e601641a885a50562113a0d1d10509c6221c22b81b9065209e42f1806b0b6e068c098812f225a03ac0fc83350ae106e6443832904f2138c31588570f0e16dc194827921d204bc896855d1e82337414d4167865207541a18019021a06e4190816685770e7415d429b87c6173414d4009858a0f54004418f831e0c52188c6b50c161b9c18842398c021ca20c7c4ed0cd903e68c88f6b04f902be2a582ba806b016401a8639032e19c475b86c502ce1e0484485dd0c82192c33680f9015e3c2a044c5bd002e022201cc239047600e4309403580b200d43c48638806b18e40c78059006a064c33542e59ef20bf201ac059031e4abc1d881670cde19ac01a864107b212ac160834901ea0e8429892050f92200c17286c50b66148c2fd91bf0865063e87c863902da063c29f85e502da00d40c743458cb6336219ac53508b618f2193c059064e405459743278c4e1894579431582460062176ce21027636ca161c2c3028204dc6d842c39c2a04ec6d742bf80ce39cc6e3927d1c390a266e881371b89086e8539148842f085c09e81431ca1085e73581371d31082e20985bb0bc104961f191210249073e158805880a30e6402883ec8387058489083fa83330aac02c41238cda107427b80b680170ea4091800a8303153c1fe400b8a961cc400541659d2a04ec6f6413f818e086c9258de4824f189417c41238a963d9208ec5bb08c1045e29b85e481bf0d8437e87290952139c28787250b5e146491540938a92059203ec533078e082c08488170d8a221406f872a80b3024c339805913e6006403e8287155101f6339801901362a9c29b8783094a2a4c339805913e6061c4eb818914de0f1c04d8aa703c629343988019144a0ad422e807d024e297a068c3c71659026e02c89f30ce6026c0c389d68137026c53780d1102e1f1c8178a9281a3026c537867301a22aa4087848e81a3026c537839d078e0fb42eb809b14de0e741e383ed068601644f986730af60d5c5268a0d030e0bcc4eb80190a8e0344371875b1126223c6ac815d1449034616283df1f8a03440f582b500ba)) (q (ReplayFast.packedGroup 6 0x6644e742a3831e06245338187139e0d341e08199816a2a0a049c19915160e7400f8093003106660c784af07ca28cc0c782a3143a45fc0cc43118efa25240d74307821e063a17fc1e10032107404a8a8281fb0c9407e42fd93fe27e44e08a050d9e284217bc6191391027e54589d9013e289a175c4bb031d0b9e009804285cb0064097808706a2096c72742db830e063a0e9c1d30566016216bce23027a38ba167c49325290a1e1bd8377052e126414342bf9dce01446f642bb9c22014478842ad909a3fba153c28722e50866013846f04310a6e2b680f48527297c2d08bbb0c4e2d42146c39b0732270a145c28b1e0a06946fd428b81ae01447014165864a149c07e401386c6165c0b281e50026470419185f7090d0a1e1bb90a8850b0b5c73a42818616063213cc1a300310966241825884e336dc0d08e3284cb381c0da8dfa84bf028473742598d4a03d2129c7770c9d094652c8a9704ca291a123c1612021091603190ac847303d40248116844701d40428223047237cc2368df6847311ac2378dfe844701d404282231b6e11a46da4223810a01d46dc41d78316063a0cac189031d064e2a5820c825731148368b8f1f1903f6395872903ae1ac204dc18f04461e3c15080fd06ce18841c08d510706064c1d6818b040202140ca864d02aa026c095419581fa02143238239032a46ac095826e832b1cac392869907d6065211cc307022e1b6411c812e825704ac0d8811684730fac803837e84031e3c12a859b04f6183c0eb87b283f31e0c26241eb87520e9c4e141e38a9e063a0ebc6b70631075606b8f0683a728043298a2e838b10b42f941c1885a09c2028c43700a106e62f38050836b10d402841a5887a01420d1c4f100a106862208050830b10fc028418188760142004c359001105de30d817682f70f145a240d586ca03520b9d179097905b634c866482d32de41e841658b1e123209cc1e3031d048e32d840682030e7401383ed157a205c2978d2c81c716c42ec401f8246155c3bb801f0a7215bc24a833c81af10bc028401f82460a1c00f818c8187034c0b2409589ee0142048c6ef08e5017602e818b01221bf405f8189109902460c581890a4901760c4841d109a038c097818b02720402025c201030900c6048804b0b7e063c0188bed083500c60c7912900ba21ac04a803103ae1c02018c5bf031e153c02590252252110c2b780310d360de204ac18f0a9e16fc0259025184e44a401882251ff6163c30a825901ce03ac08b405d8122000402585bf00ba106c613806f090609440c780210a9e11ec26580c517d901760c785bf0096106c2a785bf009640940008c272252110c2b781b5006202440f2809505220a3403780c3083a0efc19a86c109960174845838b0319030e0008ca32262174c618409588860252048c0910b7e012c0008c270526030c145886b2306178c10280d70297132c098c335031d030e048828f10d600040258c270b7e178c23f80d90936035c26580ed0262336461883ab076a0632048d129083a00040258c270b7e06d40189129044a21ac04880c309363fec037814b003641dc26686b90e4d052e01080e7022d030e221847f093e0252048c86b0002012c6139129088606d4048849f018611fc04ac6ad0a7a0162048c04b184e09e40a5832f05d621ac0009129088600c4112806f036a008404a8317012230c417f8726812302440b48167a1d6047629a818e822f047408b414b851e0ccc13c41318996157a08ec13d05cd030e075849a807f00fc061411785ce04dc09d8dc081a705140694109821204dc0a08dce8213393409d8dc281eb14ec22b805081bf14c417240dd894e0142069c13d1b9d030e761811d082d01d603a8050816f1ad401940a18806014202ec3f107ea0e52028c05100ba299204dc647098241a202ec0a10136017427e40a18142045c05b40a1813601744e68a7f17fa29da04dc09b148602dc08b80b70f8a1f4406180a101a503560db928e8187030c05b80d3831227a2061c7c50fa2006400f80c314aa3c9c54040c3816e1e442b2801f016e1e4404d87c50fa2030c5d240a19922207452a810f1501026e09880b70f22028452a80b7013601744e683a10f9e22343e48803003e034c17e86c5010603540c48ae115ba1bec57140d5816e1f24401805d139a0bf4362808323a20e841a482c10f8a201c3e887a7029604441e58f27050a0c741ba81731712075412280c107ae0a52069caf7016d028605b809b15ee0d8437e87290e4a16bc1ea82d300ba273407a80a10af20d8437e872900ba08bc1af83ad159a003c04380d51c31028637e87290e4a16bc2be805d00a2034c370409b81ba028405b810f150200643e287d1016e13b440e809a81bb0b4c02e8087016e05b4050879305420d8419c86fd0e522b3400786011c32021406ac1451b5d030e8a6810d0a9a037a050c7c5100e1f4405b8a55018600d40c480a115c63c9c5ec40c380ba273452a82c10692463c06140a18312077c140801f0dc6006405081a515ad030e3be80b70f8a1f445ea8f270137062456f4089a402484a02ec0b703162994028c05100ba3dc2028c0b700a229f48f984ce80bb02dc028828101b9014654080d500ba02dc50d808913d2014453a80c3139a0a8c04d8a308113017450d80d5016e068c4e682f714ea1364044409b816e) (ReplayFast.packedGroup 6 0x56c0aec0e705bd056e0c78539029e126a0aac283015904960c78539029e045c83784c905c5043e0c78539029e1242072c18f15ee063c0eb8187213a15b40c780ad0a723eac5a5841d21a902b60c7818701f604bc0eb801900f601e41dc814f022e0394056810f1f6e20741e987d1102a294c2bd8a3e821f02b4077ca5103c229ca056c9e513ee279c05689e281cb063c12980e505f501ee03c807b021603ba07cc0f91fda374a07cc14102763942077c18f0a7203bc07a871f217d03be0c78ce10772046c840407b831e075c07d836d066201e41dc824b030e01ec84e826f04ea08cc07a81f121aa108407c802080f7063c0eb807b0772061c84e810f096603ba087c313031d03be33484ee80f303ec0eb810f00720cc47ee818f03ae03ec087803901e60cc41a181f100f601e43028021047603bc07c8ce110d503e60c78001029e039c19a886a81df063c0dd80010a72153c1dc824b030e053c20e841f025e03e41c080ef213a039c7b08fab0a8503be0c783b9210203bc13684cb0249049e20e807e823706ac4358c7c821f046c087833109d1046e0c7824b01f604540c3811a824b0cdc2e4411b803213b400c825113d904561f28680821f063c1dc853900c64322085c4970c1101ee08583e700f5042e0fc818e80f7063c0ff863b00f617542d380f4809b013403940fb87ba092c07cc839052d037e0c7829b0e4103762d68430814706fc0c740a1831e14e40a78475063d026e7d5818e8127092c8d68f6080ef07f410e807681230e741e383ed224a205c27d92a0811f452c0e880f4811b3f1c0069004810712e4224404d81ba0162016cf17036a3c02014c265034201447844011802235b40d08c08802306940c08c0c8017020c02c8029031e1e440398531011e002c52c8a3f074203ec0c4815b021627943e28a610fa208441d88a63103a006401680111caa285c15789fe805b063c51682a5084a18ec50b400b831e01cc3c8808300b2023c1b0815706a206248ec818f021e14c40168093009a13b41e980190016153437e8a4f0e4a1ca490285af0dc21f14046809081272a5c54a83d30015023e0c787910756475c09c808300b200a40398a59024e2982041c029031e1e4404180d50aca024a041c0290106023c049c09514b1023e041818f02ae1e44150808f012612ec3594093801e18047eb82eb00e6088c04a8a06811f0a840418035070a063c3c891d706c21c9437e8b60810700d4014818f0f2217fc13d861b01060d8415083850e55020e52c8a3f01f22982014c08300520654047803502ae27b454b8a9507960444793854b168a1f4c1a887c701360b32047c059032a00a404180730a6227b454b83cb00162a5479381390fa61ffc5234029831e0624014404d94a2042c55540298106055c039808f027203dc01480930136013402c80a3079200b40508aab03e617e404a40a18792002c1548a0e805b00b44fa409386ce0c3c0078093069e028408681110266386481082ec81430d9c039811524ee028406f411582720d9c0c780d502ee160c74b805d1cc9037e72f85251d25024e17e89dc805303dc047813906ce0eac041830f031e1e440ab807308be00a404d91bf001e0e0406a81550142024c70d85910266064c04f4093a0e2024a06ac3670f22149c10040938c0242ec2c687f31f3a35e42fa40298106023c09c818f0f22117c05183670756055c02c809301aa06dc36f80290ab1028e51e89e1032628ea049c59d054a277c0c98a26811f020c0c787910146024c06f86c5011e0dac6c7809481bf037c03940a382ae021c240818f0f2201cc29b81bf024a097a049c9e3149e064c528408f8d9627d41708aaa81070c3c0ab8073031e08440ef801f00320c14041808f032a27d44f191cd0d9603ec4ef846713ba0c3404382e506aa04543888e4a811f020c0c7818913d9020e041801f00320f2c18280730a6221145234083803e00641e581f3060a007c00c818f042246c4527407381062a340cc89eb00e6152400f801880e7063c0398a6701062a341088a8b03ae273c0cc89eb021e024c52b40838106291409c8a8b011e295c0398a67033227ac2a581d7139e024e1068a82811f020c522807314ce075c4e78199011e27aa039c083148a01cc09c8a8a80e706644f580a30a96024c4e788bf023601cc52b411b8146024c4e7819913d6020c522835d0236356409082c91465046e04989cf033227ac0518083148a0d7450e8aef23360572051c18f151a043c5468a570126273c1888059010629140cc89eb031e04e400f8a8b00320ac42a4811b143a0aac184817b14660d0c0788d390721024e0cc89eb031e028c546810f0126295a051c083148a04e4545839d031e06644f583e90146295c162835d0316223c6b891e107ba28cc189866100b1062e0418a4502722a2c0cc89eb073a028c52b8a830a560d7416283e9102a220c25a874506ae1b1450283a318ca49d2041c2ff14ae0b040c58a8b031e0a8c04186c51506075c1a48805139d0bfe0c58a8b23b20a8e0cc89eb05fe299a0c5c18b14ce05ac541418b831e062c4e791f9150506661518a5703320c1c5464199831e06240cc831714ce0f1c18a431794ce0d4c09c8a448333063c0c48a670546295c0c389cf1516071c522819906ae28140528a1d056201648938aee83330f1c0cc4315830e))) (q (q (ReplayFast.packedGroup 6 0x7f636281aa8397276c37489c8824b16b42b18607024a072a0a0c3d5028107b602c800b00e618944ec41b989da281a0a0c59f025e0b2c8f14033801626fa001c03300060284706400380a2000a019c00301ae01446ff4007823a03cc87340038006001c0a080f3024e07b4022908300650506003800303721e747eb81411cf106e60dc80a11e1906e600381b9034a3bfa0dcc00700063f5c019c1a51e25001e0018df71c0a16c420985b1250e049a001c1a11bee06046ff80031c1203cc2794003830237fc60980070066000c07981f3096100ce0c08dff0d6a03cc7da8ddd030237fc3ce8dc709aa00cc17581b900b107de0938131008a10642c2858107fd06b604d8023035a160a0eac71f029106f60de8fd703a906f67eb81bc83ab37e406b8e010142384a0dec1a3034a014409d80191e06359c6b28e9b011e124a069c5d11d9a06ec0b640b7851a4492049c181034a0a22013c3c7004d01ee23d8022807f39b40da8e70807b078c053402d88b21c3c6ef4023805a018c011874b021e47ec2c1871b0b0e01fa016c0a100f600fa011c10f007a160403d80a10b6e03d4031842b005a16e4026808500fe42ec063802301d2160c04a80ad0e2a1bf42118a6903aa0b641a68b94807b043c03d80a1007a00fe93380f4807b013405080630126001401f833f09d2429c01e80e90b0602dc92f837d10e6487a05bc65121f6151201fc07b0142018c06986510caa0eec01f808500fe008e0fd802d004600f401d80b681a7018c2c486110c1e10ac2aa9075010a42ec2cc8023007a07ec01680b7818e025426b81b51e0602dc736407b80f6024c05080050baa16b435287190ed61c4c0fd80e9015a1c7c328816d0c22499c2a080d300c608d42aa9075009a42ec0de80c703ee3bc47308eef0d6a025401941f7809a07dc04a8a4681a715040f88afd0a3e137c02680d283f308141b8860c83ef0b641424167815a1ca2055cc4510d602ac0b341f3811e12420eacee7036a3bb2016c02d030207520f8c2bf01ae06946f541ef8d1e01620c7c0491f71035606a818e83db0c6c0c7412b8256063a0f4c201031d017602e818e807f00fc0c741e79f1a063a0f0d1b7031d05f60be818e832f065c0c741df895a063a0e8c38f031d06fe1fe818e837718ec0c741b78572063a0d6c25d031d06ae2cd818e832706b40c7418b8896063a0c4c21f031d061e26c818e82f709ac0c7415f82be063a0bbc255031d0576124818e820b04140c7415b8b2a063a04ec09d031d05565f6818e82932bdc0c74127906e063a092d1b9031d048e812818e823715340c7410f8f1a063a07dc553031d03ce259818e81d31e0c0c740e78eee063a056c791031d029e2b7818e814315b40c740938ad6063a047c569031d01ee2b3818e80d714e40c740618a6e063a023c18f0a9e0efc1f784e0802f18dc5394001831e053c12583b90072000400b80472102029c03583dd04c607bc1658345072a145c7ea829d0fe20184324406b8bc607da023c18f0002075c0c383b9049642741378047012501862d685b50e4d005e00b818f0072018403581d7000207b41b683b9030e02b48404001800203cc0c74001831e00e40f481e50a72053c03d8001011e028438585f10b1e153c09140a1831e0ee429c814f0e6a15441d782fa811f063c0c3803903ca0004097807b03d218ec0f381d70772023c05980a701420cdc1c8909d224502b684e81168143063c30881ad0be21942047c18f0a36145401c81e90c760ee412588731ec209d411482270c22194423b80a101e900060c7807b007207a431d81e706620ee412586ef0002039c0478f6104ea121c43d408f807201ec05680010166043c047400183ce0ee40008873071a13942bf40e7831e15341dc8539029e147c2008107014e4202056c1e70662049a03dc18f007207a431d81e703ca0cc41dc81870a72053c03d854d01ce02b433a822f044e1c9c63e863f0b6a132432d854281cf063c2a68539029e33842228f9b020e143c28f40ad831e01ec2a6803903ce0cc41258539029e023c0f880210992139c24983871f4d025e25b818e811f00e41dc808f1ef600c408d8872811f063c2a68539007207a431d81e706620ee41258511000a03d462685fd18fa18fc074865080f7063c047807b0072079412981e903ce02b404b80e70c0a3f1a073c18f0ada42c2056c18f011e01ec129803903d218ec0f283b90a72053c11782270e4e42c44398c7d0b6a02cc328865b0c22159c28f4097831e061c0f2812f03d2079c1dc824b029e052432d8335022e025c07a8f7b1f8d025e28881f505a9023e01c8331077219d4112822d10e602cc047811b01e9023e331818e80f7063c0c3803903ca04bc0f4863b03ce0cc41dc824b029e145428b82d1072a0a44147809701ce132c8408ce1023601ec33a8225045a31f492680de80f7045c1e1911280f3063c2b680e4807301e4125807b015a049404780e1007209042fe8299052a1c64389838107c20efa01cc18f00f201ec04780e10f1a0ee42b68ce1210202b407d81d7007210748bc804d057d023e0c780fb030e14a403d807902aa023c072c485028a1032047c18f00f601e4056854d09ce1c4c12081d70772092c0c3909d0ada039407a8239011e09da0aac3b904960572092c18f015a01ec03c80fb0772092c0c3812502aa) (ReplayFast.packedGroup 6 0x3a74750805b01f1008608e8205090e05ba00dc07700420034210841900ee0084034815503f602640f180bb001a10840168053085200c4213801b0b7e30440fb40538b6e0312016c585083100860a481fb03c601dc05d80b9083a0064207841f006203cc02781310042132c10280eb0036026480e83f70186116c38780dd00a604541df829703220f74095870b041e00b2010c0f303c601dc0fd80bb0172006c04c80c3082200840688483015601bc02c40d183c601dc0a481fb017602e420880210036026480e83f722420344067901b057a063206ec1fb03a503460fd89fa818701dc0fd81e30176009405c40bb82f6212205cc0f3003607ec03b80990e1e02e405d81a52252376a05dcedd040e082205cc1810442082204cc06321fd01de079811d03f63f3c122807701e603d203bc1fb0132001c0a4801b0baa1a940ea876b089a01da037c13f0e1e1a5c33d401b81e601bc02785e30176006c018c65b081e001200dc0bb03f62c0485e85e308b604c4068840f0822006c0fc84cb0269006e06181fb160202e42f18f2d16c6006c301818c803707ec068841d00322c0407980310bc602e40ea806f017643fc0488411081e030c81387e71e5a2d8c09890bd16020f742f1806f031a0e7c00d84cb00a6496493580ef022607bc6ba40d181e604740f181fb00de02ec87f85e30172075479690bd08b6221c200835d01273f0c0498108818707ec03780bb21fe02e40ea803101e6078c08e8561014d02ee0fd811d01e601bc05c81d51f9e42b407a40b983f6047405c80bb02ba212205dc1fb017203cc08e80071f9e03743d081310b5a44ec85e8b0107ba01bc07981e3023a029c12c8713037e02b405d80a9031a04640aa81cd0352195c06740bb81d603b419d40b983f600c403780f3023a03fc87f90ad1f9d00c601880988137025c07a4099800e2e3c04d40918426031a041d07d026101e609c808680e301c408b80830f3a01e40f8408380e2045c07980c303e206940c08049210637ba038c59900e2035c04181371d2a028474c408380e206d406b808503f6018c85390bb1cc2398c70c8495045e125c7338e5b046238e2038ce93026e397c03190ba807b0654097401d87aa3cdc8eb400b85d6007403080e905ea002c2ea8606801700f400581d7012a274201ec5f700c203a439980710072051c16780e4807317dc0dd80e900c20bac116871d0ea60a1c15a401d80e20bac0398059007a17f403e802321f6160c00e8099012229c45558083078e0aac1168369147600e452784bf13b1020e175807100fa008c00e85fd21f6160c328824f01c2125c0418ab11f2e45dc07240998016075c4ec401d80e201f42fb85fd003a0dac04c401d80e614bc175807100fa17f487d80230c3617dc0488099045a0da41b18497021600740b48a2f05e228aa04fc497059e042c00e806b02d20404517409985d6160c14f8651049e008c32d80e101ca1eec167872500d606c47ab91fa8123007c18380bb031604bc38b80e481070bac02c8a3b01062aac33081451df1020e00f827880fb0bac02c8073000618940418a7100ce02e403e8193072501f6175805900e6000c312807d00cd020e17581d703d901f65558a4f00e60bac53883c7097e27640008392807b01cc1758059141e158c3128002806b020c4e8403380d63eb2013c08701c10096668802500fa009c0ab818d07be00cc0d58105065a00f2019c10f097200942ff8033006a0d7407e4035821e12e4012807d004e055c0c68035032e483c00c84ed010729a454a8a97038e291a03ec10f06c2020c0d585b503d100f607d8183093e05da019c10f0b6a020a013c10f0972009c01e89ca804f17fc01a810f097200cc04181770c36197401389d913a2024416e834302ca271a019c9db004f01ac0ae4025883a17fc08784b90032009401e81e302f602d40ca87af0016197404f89da804b006404c85f1097217fc0128027021e0b6c01a8033010605dc30d865d012201f2013c10f068603f2012c0350032026401385ff021e00941a185df2161026601385ff006a043c394834301320b6c0ca8019016a0096012807c816b13b45344025804a13b454a40258a8e0e7401281cb01a1026608286c5004e026408784b9003202d40f180db9f5e029a05ac5ff006a043c25c81d70f5e020c32e861b013e3f9453081db13e9027e4df81db139102660138035013200645558a6313ee29cc64881d70fa63f644ed4099821e0414362803500322aac53189f70a920e747f187d3110a020c30d87490a562a5a03ec4ed152d009e013810f097200f6035803c80672aac5308fb713e9009e01a802701aa2a52013c09f0066043c25c8195004e29cc4ed8a63152e13b41fc801914a233f4041817702520312013c10f097203ec053852102f6036c01380d513a1009e1e3802714b203dc05a8d25068607f2013c1c7078e01cc04c810f09720d340bf80b503b201f401382190d8a291c078861b08da04141d982e91e0a21ac18140db832a29a406ac4ed0bf100ce01a810f031a053400580d50066020c4ed89d91392271c793861b0fa6221413e89d0813f00d410080db006a043c039809f031a0bdc29781eb0016035404189c713a20d440ba40db8332065404f861705ee07fc1e6834d01b6270c05a8a1e8403043c0a441ff8b26272a0fcc25703f1)) (q (ReplayFast.packedGroup 6 0x279c16d841d139600643e58893031206fc53840178eb2107400b801880472ff45344021939229645fe8a60803f137c8f7401d823a093200ac0f31e4900460a98030801f043c0128003002200343dd8728801300240ca8361015a0084004841d00050026004800f003e02b410b801d015a005479781670e56003c00481d7010e41c40ca86df0602117c814823f02e2493c20e80970146140c0bc8da2803b078c00a80ad0e56003c0be81d7003a41c40fa90af0135007600a81670012007408b84e500790076004801d005100560078009002a007e20e803c803b06547ad4015805202b4007805d0c0a00aa007c1d7001e41c40ca80ad00123e6c006400f815a002400780e100be06548a0400f815a0032004c00f001202b42b281d7004d002605680090dfa059c117801c801f02b40eb800f0aca0214013400f883a00260568149032a007c1ea80ad0012008c012888720a900260ca801f015a075c0078015034e17bc00490ad0112045a011c195003e02b401185ef005202b4015c1d720420392011c195003e02b40eb802b006600642c1802d05ae008c025402d805a04ca019c1d700f100b601180188057065400f8029815a085a00fc029015a007c15680e0803f078c0568097014600cc0df815b0a1200b42cf802507aa0c1c056801f1dbe17bc0158d8f1e5e056481a8404806702b4032812d249e069c0a0802d003e117c30281e5223e363a016c0ad00520382015c1e5054d00a642681d7017d004630080108047044c0154021825e006412d802a803f45b42d44011804a043c0428036801718d451a400384f2046c00f802106d60da41b18029037e00e400185990aea018c03f90a703ce002c0cb810f0046013410d861d0b49002e85390bb006606fc04a8034800700e4014802106d2046c00580f50022000c024810709a601ac0434003800600a400580110072046c010836b005a047467080a7031a1c5408f80050a3e131c01dc11d084a109c06784870162122a016c17301e9000e014800b01ea00841b18369007645e49338003007e0134087802c807f03d4618811b037e031c13882670b4900ee08e80290016004408d8039000a147c26f802106d203d420080928073046c01481bf00420d8c1b4800b0a2a141c28e851b014e1c5438d810f0b1600e401d80df007e01ec001403f8a36147428a81310236141c053810f037e019a01dc06d0b3215d403f90a72176411416d81ad0912013401f861d15f100e608d85150052141c053851b0a3a00e409880228073046c28a80290a0e029c2c5806d015e1c6c38a8021001600e410d807e8073037c01c8fb5047900e628d851d0a2a04c2014c0a100521eec006402f812a29a2014c02f0016028439080f309e600a2017c00b01421c8401080f3084e0bac1b4836b0aea032c115810b005e023c01c91fb0e66124c006403984e60ad2010c039014200e408780ad001600ec00d811b023a021400880f5000a007c2138131084a132426384df225201040108053210e02a4022818d08322d8c81a402188b6047407a84a100a22d2c0108109058601644fc82611d9d014602285768083091c0db403b810a00e4087802301d2002c00180f51f6a01340488173064d00e60058149010a00a4105800c806f0bac016400b806e42cc38f871d0e2e003401684e305d601640ea81bd00e6049400580031bd2384431186250c3e02540ce85cf0d6a090a01bd0b30e3e00dc0a4800b005900de13c836921661c7c01b82db010e0d446e440378e3e046c1b580db003e42cc57e85fd0bee196c1b1822d0686052401c807d012a186c069800d013e2a52005c075001500c639b814a801b014401b8031001a00ac02085750076125403190a700b6015c09b8e1e80b704dc73d405780ae0adc3f2885100b606d4787405b8b8a1a340664057836a3b0201dc03b078501460068085046e0106015813d00e100de00680310056018c85d81371cde035c73b40318b320036006802d851600b40188f1b034a381a018c1a10302380a016c02d0236029c08e8fd6805b0524046400d801a00a4002802b01f245ec0d1813b003230840f98720801b00b400682eb0056125c24a8fc9003e03cc07c80e5012a04ec071915f00821c5c38e8dbd1c1e00c46f08dbb1c260aec02b819b0b56022c2e586b500b22a5c32f8661019100c67eb8dfa805b0bac0158031005a17540288279023603e4072809522be1c5c38e8de11c26139c15d8163006e1ad483e810703c20b6c0b082d306d20d744f681b3010209cc088801b0526000a018c0f3200900b6015813b1bf500ae0188e9f01e600c474f8097005a3a840da81a11d3a00ac6e9402d80623a7c02d84550059016e0188e9f012e374c028806e8063016c74e814900d201dc02d8e9d088e3a8407c807700b63a7401880a3031e3a943488058806301dc02d8e9d088e374c251868501f2012401882211c4a0714429882b03c60704053846d1f723a9203bc0770292016c0348e9c80ef016c74e8ea1030a3f7c6e9405b829201dc041805b00b1020e01280d680ef3a8406b8697004a0162034c4a303c6029c22985b100d2048a037cfd71d3901a602480f880b7128c0f186950d1e3a9475381bf02d900c60208ce519ce058404181b0805b00b404283c30b3200ec74e8e51036a3a8411b81431d3100b66e980510342) (q (ReplayFast.packedGroup 5 0x1cc32188830fa222343d48007001e0fa402c89ed13a20f1494d857b1e1600640058a4702062962003c003003a003c02c800100e60014321888d0f52222c3d3800302ae13e48c9800714b20b3415980a5140d001e0078059000201cc0028643111a1ea415884f905660aac50a8a3f13fa010c5154005952a000e06a80948003009c008800307d20014000818c800b003c00280110006001c02c82b100060f1c4ef8a15013a09a2000c0050002003c00183e9056a078c22d814f023a004c0af84710b81004e21381c2800b000420e801100060fa4002401183c6000400183e9023a054422d80f3083a061c26984c7099200ec00782b4800f0044001800700020b6c54b89db205e13d43e382f3102e13e4531401183c62a5c0ef8094800f001c54b801121a2000a008c2031556003c059800300b205ac528801b142207241558a3c800300040cf8a96800f003c0018059056228a2000c00f03c605240798019000601641e3854700020b6c00382ab00220364851865d0eba02dc44987c70562270c074801e8023003c2f48058800f003c00082db0036000c02c8015000e270400882ab1389001e00780190006006c02c82ab03720064003861b002228ec17c8a348023061c06c8b6300260b1c0084007800e049c0228017030e0364008401789da28d200ac1e301e606fa000c1e301e6006400a89ed037e003c001801713be0f1c02c89f5073a0aac4f0802107da0d344f2800102420852010c00f00b2000c15589e1102a205c44781890f9600044df401183c603cc851867f0cf2116c08e8421074a013c0088047090e103c003401580060fa40c6800f0006016404e82b11106006401080230406005430d81d1018244543308a35065628ea011c00f00b218cc5094021801e0064001805905623edc00084ed143d00060a7801b016600040e480bd13fd007e1a6902f0042003c02c82b30c620b9c503401d85b6274200bc00f039d0016079828080070524007800901d229c40018019005229cc02c8017145e19847b380051126279c3e382db0046272a00bc00f002e00240748a7100b200740a882db139629a428080f7017a07743138a18803b005c00480e9005229cc4f3801b013a280444183a3098500160018019001200a41778a728007107407981e3002e002457e800514d2006c500801d005229cc0df80030dfa29c4295801f005628bc01282db05e61402012c00f001200a4539805913ce063423c8024805749048f7827f13cd007e00780170012006c500802914e60164330801f145d00a618380178012005c539802781ce0522012c30b1431005e004802f03c6002452980f3002e) (ReplayFast.packedGroup 2 0x280090002000a002c009000210740174003816a0062000c1e30002000c0748139037e00140398a47000e2a5c1e3857b097e20544e887d105b627b48a68097021a0032003c00f000a0164316805500050016001806101d2028c04a400387d2001c0d7800f000600141ce80590002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32566 : (runProg 6 (evenMask 217) (s32566,get4 s32566 0) p32566).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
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
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h44 h64 h72 h76 h80 h99 h103 h106 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s32566 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3564,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z992,(R (R Z4788 u8 8) u72 72),Z992,Z992⟩,⟨Z1712,Z5986,Z1712,Z1712⟩,⟨(R u124 Z2672 124),Z6861,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R Z190 u72 72),Z3868,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u24 Z1155 24),(R (R Z4867 u8 8) u72 72),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1968,Z6158,Z1968,Z1968⟩,⟨(R u103 Z2833 103),Z7307,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z506 u76 76),Z4210,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1353,Z5331,Z1353,Z1353⟩,⟨(R u45 Z2312 45),Z6386,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3038,Z7745,Z3038,Z3038⟩⟩,⟨⟨(R u80 Z758 80),(R Z4527 u106 106),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1489 93),Z5541,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2506 113),Z6654,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u124 Z3301 124)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3633,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u24 Z1008 24),(R (R Z4807 u8 8) u72 72),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u103 (R u99 Z1798 99) 103),(R Z6026 u64 64),(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨Z2742,Z6921,Z2742,Z2742⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z3982 u8 8) u72 72),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u24 Z1202 24),(R (R Z4894 u8 8) u72 72),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u103 Z2027 103),Z6196,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2872,(R Z7387 u64 64),Z2872,Z2872⟩⟩,⟨⟨Z554,Z4294,Z554,Z554⟩,⟨Z1384,Z5376,Z1384,Z1384⟩,⟨Z2329,Z6434,Z2329,Z2329⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z7816 u64 64),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4666 u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1506 29),Z5613,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2527 49),Z6696,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3762,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1040 u88 88),(R (R Z4827 u8 8) u72 72),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u44 Z1838 44),Z6070,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2773,(R Z7106 u64 64),Z2773,Z2773⟩⟩,⟨⟨Z300,(R (R Z4014 u8 8) u72 72),Z300,Z300⟩,⟨(R u29 Z1255 29),Z5117,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2070,Z6242,Z2070,Z2070⟩,⟨(R u113 Z2939 113),(R Z7530 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4370,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨Z1412,Z5422,Z1412,Z1412⟩,⟨Z2382,Z6518,Z2382,Z2382⟩,(R Z3179 u64 64)⟩,⟨⟨Z925,(R (R Z4752 u8 8) u72 72),Z925,Z925⟩,⟨(R u29 Z1554 29),Z5713,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2574,Z6753,Z2574,Z2574⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3817,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1107 24),(R (R Z4847 u8 8) u72 72),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6114,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2796,Z7240,Z2796,Z2796⟩⟩,⟨⟨(R u1 Z421 1),Z4138,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1328,Z5273,Z1328,Z1328⟩,⟨(R u99 Z2232 99),Z6286,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R Z2997 u106 106),(R Z7626 u64 64),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u80 Z708 80),Z4446,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u124 Z1446 124),Z5471,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2435,Z6558,Z2435,Z2435⟩,Z3242⟩,⟨⟨Z960,(R (R Z4770 u8 8) u72 72),Z960,Z960⟩,⟨(R u93 Z1592 93),(R Z5848 u106 106),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2616 113),(R Z6805 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3575,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u24 Z996 24),(R (R Z4793 u8 8) u72 72),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1735,Z5998,Z1735,Z1735⟩,⟨Z2681,Z6875,Z2681,Z2681⟩⟩,⟨⟨Z194,Z3876,Z194,Z194⟩,⟨Z1167,(R (R Z4872 u8 8) u72 72),Z1167,Z1167⟩,⟨Z1973,(R Z6166 u64 64),Z1973,Z1973⟩,⟨(R u24 Z2844 24),Z7318,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R Z510 u106 106),Z4234,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1357,Z5339,Z1357,Z1357⟩,⟨(R u109 Z2316 109),(R Z6398 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3044,(R Z7758 u64 64),Z3044,Z3044⟩⟩,⟨⟨(R u80 Z813 80),Z4546,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1493 93),Z5550,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2511 113),Z6664,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3305⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3641,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1019,(R (R Z4812 u8 8) u72 72),Z1019,Z1019⟩,⟨(R u103 (R u99 Z1810 99) 103),Z6035,(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨Z2750,Z6951,Z2750,Z2750⟩⟩,⟨⟨Z282,(R (R Z3990 u8 8) u72 72),Z282,Z282⟩,⟨(R u24 Z1208 24),(R (R Z4900 u8 8) u72 72),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2044,Z6212,Z2044,Z2044⟩,⟨Z2880,(R Z7396 u64 64),Z2880,Z2880⟩⟩,⟨⟨Z558,Z4310,Z558,Z558⟩,⟨Z1394,Z5381,Z1394,Z1394⟩,⟨(R u45 Z2334 45),Z6442,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 (R Z3103 u108 108) 124),Z7846,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4678,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1510 29),Z5639,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2531 49),(R Z6708 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3767,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1065,(R (R Z4832 u8 8) u72 72),Z1065,Z1065⟩,⟨(R u99 Z1850 99),Z6082,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2777,Z7175,Z2777,Z2777⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4027 u8 8) u72 72),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1287 93),Z5198,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2122 109),Z6254,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2964,Z7543,Z2964,Z2964⟩⟩,⟨⟨Z618,Z4381,Z618,Z618⟩,⟨(R u12 Z1416 12),Z5434,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2395 45),Z6526,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3183⟩,⟨⟨Z929,(R (R Z4756 u8 8) u72 72),Z929,Z929⟩,⟨(R u29 Z1564 29),Z5739,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2579 49),(R Z6763 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3454⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3825,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1128,(R (R (R Z4852 u8 8) u72 72) u106 106),Z1128,Z1128⟩,⟨Z1936,Z6126,Z1936,Z1936⟩,⟨Z2817,Z7245,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z446 65),(R Z4162 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1335,Z5308,Z1335,Z1335⟩,⟨(R u44 Z2243 44),Z6350,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3018,Z7694,Z3018,Z3018⟩⟩,⟨⟨Z715,Z4470,Z715,Z715⟩,⟨(R u124 Z1454 124),(R Z5490 u106 106),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u80 Z2476 80),(R Z6566 u64 64),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3261⟩,⟨⟨Z969,(R (R Z4774 u8 8) u72 72),Z969,Z969⟩,⟨Z1606,Z5954,Z1606,Z1606⟩,⟨(R Z2649 u60 60),(R Z6817 u64 64),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1000 24),(R (R Z4798 u8 8) u72 72),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1751,Z6010,Z1751,Z1751⟩,⟨(R u113 Z2713 113),(R Z6882 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3881,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1192,(R (R (R Z4884 u8 8) u72 72) u106 106),Z1192,Z1192⟩,⟨(R u103 (R u99 Z2004 99) 103),Z6178,(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,⟨Z2852,(R Z7331 u64 64),Z2852,Z2852⟩⟩,⟨⟨(R u12 Z518 12),Z4258,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1368,Z5348,Z1368,Z1368⟩,⟨(R u109 Z2320 109),Z6410,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3082 124),(R Z7767 u64 64),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4574,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1497 93),(R Z5568 u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2517 113),Z6676,(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R u124 Z3309 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3694,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1029,(R (R Z4816 u8 8) u72 72),Z1029,Z1029⟩,⟨Z1830,Z6046,Z1830,Z1830⟩,⟨Z2762,(R Z6991 u64 64),Z2762,Z2762⟩⟩,⟨⟨Z292,(R (R Z4002 u8 8) u72 72),Z292,Z292⟩,⟨(R u24 Z1216 24),Z5088,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u103 Z2057 103),Z6220,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R Z2891 u88 88),Z7499,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R Z562 u76 76),Z4326,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1402,(R Z5399 u106 106),Z1402,Z1402⟩,⟨(R u45 Z2338 45),Z6494,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z906,Z4691,Z906,Z906⟩,⟨(R u93 Z1530 93),Z5662,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2551 113),Z6715,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3794,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1082 93),(R (R Z4837 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1857,Z6090,Z1857,Z1857⟩,⟨Z2781,(R Z7187 u64 64),Z2781,Z2781⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4042 u8 8) u72 72),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1304,Z5218,Z1304,Z1304⟩,⟨(R u44 Z2150 44),Z6270,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z2970 u60 60),Z7559,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4394 u106 106),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1424,Z5445,Z1424,Z1424⟩,⟨(R u109 Z2411 109),Z6538,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3206⟩,⟨⟨Z933,(R (R (R Z4761 u8 8) u72 72) u106 106),Z933,Z933⟩,⟨(R u29 Z1568 29),(R Z5770 u106 106),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2602 113),Z6773,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3460⟩⟩,⟨⟨⟨Z141,Z3847,Z141,Z141⟩,⟨(R Z1143 u88 88),(R (R Z4857 u8 8) u72 72),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1947,Z6138,Z1947,Z1947⟩,⟨Z2822,Z7266,Z2822,Z2822⟩⟩,⟨⟨Z459,Z4174,Z459,Z459⟩,⟨Z1342,Z5317,Z1342,Z1342⟩,⟨(R u44 (R u12 Z2251 12) 44),Z6362,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨(R u124 Z3029 124),Z7710,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z742,(R Z4487 u106 106),Z742,Z742⟩,⟨(R u29 Z1473 29),Z5517,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2490 49),Z6610,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3293⟩,⟨⟨Z983,(R (R Z4779 u8 8) u72 72),Z983,Z983⟩,⟨(R u80 Z1642 80),Z5962,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R Z2653 u60 60),(R Z6838 u64 64),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3616,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1004,(R (R Z4802 u8 8) u72 72),Z1004,Z1004⟩,⟨(R (R Z1762 u97 97) u106 106),Z6018,(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨Z2731,Z6906,Z2731,Z2731⟩⟩,⟨⟨Z247,Z3886,Z247,Z247⟩,⟨(R Z1197 u88 88),(R (R Z4889 u8 8) u72 72),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 Z2013 103),Z6190,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2867,(R Z7352 u64 64),Z2867,Z2867⟩⟩,⟨⟨Z529,Z4270,Z529,Z529⟩,⟨Z1376,Z5363,Z1376,Z1376⟩,⟨(R u109 Z2324 109),Z6426,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3089 124),Z7806,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z830,(R Z4650 u106 106),Z830,Z830⟩,⟨(R u29 Z1502 29),Z5598,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2523 49),(R Z6688 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3741,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1036 u88 88),(R (R Z4822 u8 8) u72 72),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1834,Z6058,Z1834,Z1834⟩,⟨Z2769,Z7042,Z2769,Z2769⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4009 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u24 (R Z1224 u8 8) 24),Z5103,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R u103 Z2062 103),(R Z6230 u64 64),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u113 Z2927 113),Z7516,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z573 12),Z4350,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1408,Z5418,Z1408,Z1408⟩,⟨(R u109 Z2359 109),Z6510,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z921,Z4714,Z921,Z921⟩,⟨(R u93 Z1534 93),Z5671,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2555 113),Z6726,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3810,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1096 24),(R (R (R Z4842 u8 8) u72 72) u106 106),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R Z1894 u39 39),(R Z6100 u64 64),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2785,Z7212,Z2785,Z2785⟩⟩,⟨⟨(R u103 Z346 103),Z4122,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1322,Z5237,Z1322,Z1322⟩,⟨Z2189,Z6278,Z2189,Z2189⟩,⟨(R u124 Z2976 124),Z7582,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z692 u16 16),Z4422,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1440,Z5459,Z1440,Z1440⟩,⟨(R u109 Z2421 109),Z6550,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3211⟩,⟨⟨Z953,(R (R Z4766 u8 8) u72 72),Z953,Z953⟩,⟨(R u93 Z1582 93),Z5788,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2612 113),Z6798,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3467⟩⟩,⟨⟨⟨Z177,Z3855,Z177,Z177⟩,⟨(R Z1147 u88 88),(R (R Z4862 u8 8) u72 72),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1962,Z6150,Z1962,Z1962⟩,⟨(R u103 Z2829 103),Z7278,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u12 Z475 12),Z4194,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1348,Z5323,Z1348,Z1348⟩,⟨(R u44 (R u12 Z2260 12) 44),Z6378,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨(R u124 Z3033 124),(R Z7729 u64 64),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z749 u16 16),Z4506,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u93 Z1485 93),Z5531,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2496 49),Z6618,(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R u124 Z3297 124)⟩,⟨⟨Z988,(R (R Z4784 u8 8) u72 72),Z988,Z988⟩,⟨(R Z1654 u88 88),Z5974,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u124 Z2665 124),Z6846,(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3566,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z993,(R (R Z4789 u8 8) u72 72),Z993,Z993⟩,⟨Z1723,Z5988,Z1723,Z1723⟩,⟨Z2673,(R Z6862 u64 64),Z2673,Z2673⟩⟩,⟨⟨(R Z191 u76 76),Z3873,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u24 Z1158 24),(R (R (R Z4869 u8 8) u72 72) u106 106),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1969,Z6160,Z1969,Z1969⟩,⟨Z2835,Z7309,Z2835,Z2835⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4218,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1354,(R Z5333 u106 106),Z1354,Z1354⟩,⟨(R u109 Z2313 109),Z6388,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3041,Z7746,Z3041,Z3041⟩⟩,⟨⟨Z776,Z4530,Z776,Z776⟩,⟨(R u93 Z1490 93),Z5542,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2507 113),Z6656,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R u124 Z3302 124)⟩⟩,⟨⟨⟨Z35,Z3635,Z35,Z35⟩,⟨Z1009,(R (R Z4808 u8 8) u72 72),Z1009,Z1009⟩,⟨(R u99 Z1799 99),(R Z6028 u64 64),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2746,Z6927,Z2746,Z2746⟩⟩,⟨⟨(R Z269 u8 8),(R (R Z3983 u8 8) u72 72),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u24 Z1203 24),(R (R Z4896 u8 8) u72 72),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2030,Z6202,Z2030,Z2030⟩,⟨Z2874,Z7390,Z2874,Z2874⟩⟩,⟨⟨Z555,Z4297,Z555,Z555⟩,⟨Z1385,Z5377,Z1385,Z1385⟩,⟨(R u45 Z2331 45),Z6436,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3100 124),Z7833,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4667 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1507 29),Z5615,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2528 49),(R Z6698 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1041 u88 88),(R (R Z4828 u8 8) u72 72),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u99 Z1845 99),Z6072,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2774,(R Z7127 u64 64),Z2774,Z2774⟩⟩,⟨⟨Z314,(R (R (R Z4022 u8 8) u72 72) u106 106),Z314,Z314⟩,⟨(R u29 Z1267 29),Z5138,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2073,Z6244,Z2073,Z2073⟩,⟨Z2942,Z7540,Z2942,Z2942⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),Z4374,(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨Z1413,(R Z5424 u106 106),Z1413,Z1413⟩,⟨(R u45 Z2385 45),Z6520,(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R Z3180 u64 64)⟩,⟨⟨Z926,(R (R Z4753 u8 8) u72 72),Z926,Z926⟩,⟨(R u29 Z1555 29),Z5715,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2575,Z6756,Z2575,Z2575⟩,Z3434⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3818,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u24 Z1108 24),(R (R Z4848 u8 8) u72 72),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6116,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2802,Z7242,Z2802,Z2802⟩⟩,⟨⟨(R u65 Z434 65),Z4142,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1329,Z5275,Z1329,Z1329⟩,⟨(R u99 Z2233 99),Z6288,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z2999,(R Z7629 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u80 Z709 80),Z4450,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u124 Z1448 124),Z5472,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6560,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3258⟩,⟨⟨Z962,(R (R Z4771 u8 8) u72 72),Z962,Z962⟩,⟨(R u93 Z1593 93),Z5875,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 (R u99 Z2617 99) 113),Z6807,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3578,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z997,(R (R Z4794 u8 8) u72 72),Z997,Z997⟩,⟨Z1736,Z6000,Z1736,Z1736⟩,⟨(R u49 Z2682 49),Z6876,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3878,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1186,(R (R Z4874 u8 8) u72 72),Z1186,Z1186⟩,⟨Z1974,(R Z6168 u64 64),Z1974,Z1974⟩,⟨Z2846,(R Z7319 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4246,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1358,Z5340,Z1358,Z1358⟩,⟨(R u109 Z2317 109),(R Z6400 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3051,Z7761,Z3051,Z3051⟩⟩,⟨⟨(R u80 Z819 80),Z4550,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1494 93),(R Z5552 u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2512 113),Z6668,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3306⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3661,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,(R (R Z4813 u8 8) u72 72),Z1023,Z1023⟩,⟨(R u99 (R Z1815 u97 97) 99),Z6036,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z2754,Z6954,Z2754,Z2754⟩⟩,⟨⟨Z283,(R (R Z3991 u8 8) u72 72),Z283,Z283⟩,⟨(R u24 Z1210 24),(R (R Z4903 u8 8) u72 72),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R Z2051 u39 39),Z6214,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2887,Z7490,Z2887,Z2887⟩⟩,⟨⟨(R Z559 u76 76),Z4314,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1395,(R Z5383 u106 106),Z1395,Z1395⟩,⟨(R u45 Z2335 45),Z6444,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 (R Z3104 u108 108) 124),(R Z7847 u64 64),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z883,Z4686,Z883,Z883⟩,⟨(R u93 Z1527 93),Z5643,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2532 49),(R Z6710 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3771,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1070 93),(R (R Z4833 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u99 Z1851 99),Z6084,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2778,Z7177,Z2778,Z2778⟩⟩,⟨⟨(R Z326 u39 39),(R (R Z4030 u8 8) u72 72),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R u93 Z1292 93),Z5208,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2128 109),Z6256,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2965,Z7544,Z2965,Z2965⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4382,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1418,(R Z5436 u106 106),Z1418,Z1418⟩,⟨(R u45 Z2398 45),Z6528,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3195⟩,⟨⟨Z930,(R (R Z4757 u8 8) u72 72),Z930,Z930⟩,⟨(R u29 Z1565 29),Z5743,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2586 49),Z6765,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3830,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1139,(R (R Z4853 u8 8) u72 72),Z1139,Z1139⟩,⟨Z1937,Z6128,Z1937,Z1937⟩,⟨(R u103 Z2819 103),(R Z7247 u64 64),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4163 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1336,Z5313,Z1336,Z1336⟩,⟨(R u44 Z2244 44),Z6352,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R Z3023 u60 60),(R Z7696 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z722,Z4474,Z722,Z722⟩,⟨(R u124 Z1457 124),Z5499,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u80 Z2477 80),(R Z6568 u64 64),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3263⟩,⟨⟨Z971,(R (R Z4775 u8 8) u72 72),Z971,Z971⟩,⟨(R u24 Z1617 24),Z5956,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R Z2650 u60 60),Z6829,(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1001 24),(R (R Z4799 u8 8) u72 72),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R (R Z1759 u97 97) u106 106),Z6012,(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,⟨(R u113 Z2714 113),(R Z6883 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3882,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1193,(R (R (R Z4885 u8 8) u72 72) u106 106),Z1193,Z1193⟩,⟨(R u103 (R u99 Z2008 99) 103),Z6180,(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,⟨(R u24 Z2853 24),Z7343,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u12 Z519 12),Z4259,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1369,Z5353,Z1369,Z1369⟩,⟨(R u109 Z2321 109),Z6412,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3083 124),Z7803,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R Z4594 u106 106),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u93 Z1498 93),Z5588,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2519 113),Z6680,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3310⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3733,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1030,(R (R Z4817 u8 8) u72 72),Z1030,Z1030⟩,⟨Z1831,Z6048,Z1831,Z1831⟩,⟨Z2763,Z7010,Z2763,Z2763⟩⟩,⟨⟨Z293,(R (R Z4003 u8 8) u72 72),Z293,Z293⟩,⟨(R u24 Z1219 24),Z5092,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u103 Z2058 103),Z6224,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R Z2892 u88 88),(R Z7500 u64 64),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R Z563 u76 76),Z4330,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1403,(R Z5401 u106 106),Z1403,Z1403⟩,⟨(R u45 Z2339 45),Z6496,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z907,Z4694,Z907,Z907⟩,⟨(R u93 Z1531 93),(R Z5665 u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2552 113),Z6720,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3795,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1083 93),(R (R Z4838 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1860,Z6092,Z1860,Z1860⟩,⟨Z2782,Z7204,Z2782,Z2782⟩⟩,⟨⟨Z343,(R (R Z4043 u8 8) u72 72),Z343,Z343⟩,⟨Z1307,Z5220,Z1307,Z1307⟩,⟨(R u44 Z2151 44),Z6272,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2971,(R Z7560 u64 64),Z2971,Z2971⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4402,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u12 Z1425 12),Z5452,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2412 109),Z6540,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3207⟩,⟨⟨Z934,(R (R Z4762 u8 8) u72 72),Z934,Z934⟩,⟨(R u29 Z1569 29),(R Z5772 u106 106),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2603 113),(R Z6778 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3848,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R Z1144 u88 88),(R (R Z4858 u8 8) u72 72),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1950,Z6140,Z1950,Z1950⟩,⟨(R u103 Z2823 103),Z7267,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u12 Z460 12),Z4182,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1345,Z5318,Z1345,Z1345⟩,⟨(R u44 Z2253 44),Z6364,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u124 Z3030 124),(R Z7711 u64 64),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R Z745 u16 16),Z4490,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1477 29),Z5521,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2491 49),Z6612,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3294⟩,⟨⟨Z984,(R (R Z4780 u8 8) u72 72),Z984,Z984⟩,⟨(R u80 Z1644 80),Z5964,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R Z2654 u60 60),Z6840,(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3619,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1005,(R (R Z4803 u8 8) u72 72),Z1005,Z1005⟩,⟨(R (R Z1763 u97 97) u106 106),Z6020,(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,⟨Z2734,Z6907,Z2734,Z2734⟩⟩,⟨⟨Z256,Z3927,Z256,Z256⟩,⟨(R Z1198 u88 88),(R (R Z4890 u8 8) u72 72),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 (R u99 Z2016 99) 103),Z6191,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨Z2868,Z7360,Z2868,Z2868⟩⟩,⟨⟨Z531,Z4274,Z531,Z531⟩,⟨Z1380,Z5369,Z1380,Z1380⟩,⟨(R u109 Z2325 109),Z6428,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3091 124),(R Z7807 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4651 u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1503 29),Z5604,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2524 49),Z6690,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1037 u88 88),(R (R Z4824 u8 8) u72 72),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u44 Z1835 44),Z6060,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2770,(R Z7067 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4010 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u24 (R Z1226 u8 8) 24),Z5104,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R u103 Z2064 103),(R Z6232 u64 64),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u113 Z2928 113),Z7519,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4355,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨Z1409,Z5419,Z1409,Z1409⟩,⟨(R u109 Z2363 109),Z6512,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3158⟩,⟨⟨Z922,Z4718,Z922,Z922⟩,⟨(R u93 Z1535 93),Z5678,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2556 113),(R Z6730 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3811,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1099 24),(R (R Z4843 u8 8) u72 72),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6102,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2786,Z7216,Z2786,Z2786⟩⟩,⟨⟨(R Z347 u72 72),Z4126,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1323,Z5248,Z1323,Z1323⟩,⟨(R u44 Z2199 44),Z6280,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 Z2983 124),(R Z7587 u64 64),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R Z694 u16 16),Z4426,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1441,Z5464,Z1441,Z1441⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6552,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,(R Z3234 u64 64)⟩,⟨⟨Z957,(R (R Z4767 u8 8) u72 72),Z957,Z957⟩,⟨(R u93 Z1583 93),(R Z5798 u106 106),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z6800,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,Z3488⟩⟩,⟨⟨⟨Z183,Z3857,Z183,Z183⟩,⟨Z1148,(R (R Z4863 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1963,Z6152,Z1963,Z1963⟩,⟨(R u103 Z2830 103),(R Z7282 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z478,Z4198,Z478,Z478⟩,⟨Z1349,Z5325,Z1349,Z1349⟩,⟨(R u45 Z2297 45),Z6380,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3034 124),(R Z7731 u64 64),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u80 Z755 80),Z4510,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1486 93),Z5532,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2497 49),Z6620,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3298⟩,⟨⟨Z989,(R (R Z4785 u8 8) u72 72),Z989,Z989⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5976,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u124 Z2668 124),(R Z6847 u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3569,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u24 Z994 24),(R (R Z4790 u8 8) u72 72),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1733,Z5990,Z1733,Z1733⟩,⟨(R u124 Z2674 124),Z6869,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3874,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1160,(R (R Z4870 u8 8) u72 72),Z1160,Z1160⟩,⟨Z1971,Z6162,Z1971,Z1971⟩,⟨Z2840,Z7312,Z2840,Z2840⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4226 u106 106),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1355,Z5334,Z1355,Z1355⟩,⟨(R u109 Z2314 109),Z6392,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3042,(R Z7747 u64 64),Z3042,Z3042⟩⟩,⟨⟨(R u80 Z806 80),Z4531,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1491 93),(R Z5544 u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2508 113),Z6658,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R u124 Z3303 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3637,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1017,(R (R Z4809 u8 8) u72 72),Z1017,Z1017⟩,⟨(R u103 (R u99 Z1808 99) 103),Z6030,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨Z2748,(R Z6931 u64 64),Z2748,Z2748⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z3986 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u24 Z1205 24),(R (R Z4897 u8 8) u72 72),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2041,Z6204,Z2041,Z2041⟩,⟨Z2877,(R Z7391 u64 64),Z2877,Z2877⟩⟩,⟨⟨Z556,Z4298,Z556,Z556⟩,⟨Z1388,Z5378,Z1388,Z1388⟩,⟨(R u45 Z2332 45),Z6438,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7835,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4670 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1508 29),Z5616,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2529 49),(R Z6700 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3764,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1042,(R (R Z4829 u8 8) u72 72),Z1042,Z1042⟩,⟨(R u99 Z1847 99),Z6078,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2775,Z7165,Z2775,Z2775⟩⟩,⟨⟨(R Z321 u8 8),(R (R (R Z4023 u8 8) u72 72) u106 106),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1281 93),(R Z5150 u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2082 u72 72),Z6250,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2946,Z7541,Z2946,Z2946⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),Z4375,(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨Z1414,Z5427,Z1414,Z1414⟩,⟨(R u45 Z2386 45),Z6522,(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R Z3181 u64 64)⟩,⟨⟨Z927,(R (R Z4754 u8 8) u72 72),Z927,Z927⟩,⟨(R u29 Z1556 29),Z5716,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2576 49),Z6758,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3821,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1111 24),(R (R Z4849 u8 8) u72 72),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1924,Z6118,Z1924,Z1924⟩,⟨(R Z2810 u39 39),Z7243,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u65 Z440 65),Z4143,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1330,Z5281,Z1330,Z1330⟩,⟨(R u99 Z2235 99),(R Z6290 u64 64),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3012,(R Z7631 u64 64),Z3012,Z3012⟩⟩,⟨⟨(R u80 Z710 80),Z4462,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1450,(R Z5474 u106 106),Z1450,Z1450⟩,⟨(R u80 Z2470 80),Z6562,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3259⟩,⟨⟨Z967,(R (R Z4772 u8 8) u72 72),Z967,Z967⟩,⟨(R u93 Z1594 93),Z5930,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2628,Z6810,Z2628,Z2628⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z998,(R (R Z4795 u8 8) u72 72),Z998,Z998⟩,⟨Z1737,Z6006,Z1737,Z1737⟩,⟨(R u49 Z2694 49),(R Z6877 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3879,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1187,(R (R Z4875 u8 8) u72 72),Z1187,Z1187⟩,⟨Z1975,Z6170,Z1975,Z1975⟩,⟨(R u24 Z2847 24),Z7321,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z512,Z4250,Z512,Z512⟩,⟨Z1359,Z5342,Z1359,Z1359⟩,⟨(R u109 Z2318 109),Z6406,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3079 124),(R Z7762 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4551,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1495 93),Z5553,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2514 113),(R Z6672 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R u124 Z3307 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3675,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1024,(R (R Z4814 u8 8) u72 72),Z1024,Z1024⟩,⟨Z1818,Z6038,Z1818,Z1818⟩,⟨Z2756,(R Z6958 u64 64),Z2756,Z2756⟩⟩,⟨⟨Z290,(R (R Z3994 u8 8) u72 72),Z290,Z290⟩,⟨(R u24 Z1212 24),Z5073,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R (R Z2053 u8 8) u39 39),Z6216,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R Z2889 u88 88),Z7493,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z560 u76 76),Z4318,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1396,Z5386,Z1396,Z1396⟩,⟨(R u45 Z2336 45),(R Z6446 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3105,(R Z7848 u64 64),Z3105,Z3105⟩⟩,⟨⟨Z894,Z4687,Z894,Z894⟩,⟨(R u93 Z1528 93),Z5653,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2549 113),(R Z6712 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3352⟩⟩,⟨⟨⟨Z87,Z3774,Z87,Z87⟩,⟨(R u93 Z1076 93),(R (R Z4834 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u99 Z1854 99),Z6086,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2779,Z7180,Z2779,Z2779⟩⟩,⟨⟨Z340,(R (R Z4031 u8 8) u72 72),Z340,Z340⟩,⟨(R u93 Z1293 93),Z5212,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2133 u97 97) u106 106),Z6262,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R Z2967 u60 60),(R Z7545 u64 64),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4383,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u12 Z1419 12),Z5438,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2409 109),(R Z6530 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3201⟩,⟨⟨Z931,(R (R Z4758 u8 8) u72 72),Z931,Z931⟩,⟨(R u29 Z1566 29),(R Z5754 u106 106),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2588 49),Z6768,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3456⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3842,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1140,(R (R Z4854 u8 8) u72 72),Z1140,Z1140⟩,⟨Z1940,Z6130,Z1940,Z1940⟩,⟨Z2820,Z7249,Z2820,Z2820⟩⟩,⟨⟨(R u65 Z452 65),Z4167,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1337,Z5314,Z1337,Z1337⟩,⟨(R u44 (R u12 Z2246 12) 44),Z6358,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨(R u124 Z3026 124),Z7706,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z724,Z4478,Z724,Z724⟩,⟨(R Z1460 u76 76),Z5510,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u80 Z2481 80),Z6606,(R u80 Z2481 80),(R u80 Z2481 80)⟩,(R u124 Z3291 124)⟩,⟨⟨Z979,(R (R (R Z4777 u8 8) u72 72) u106 106),Z979,Z979⟩,⟨(R (R Z1629 u16 16) u64 64),Z5958,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2651,Z6831,Z2651,Z2651⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3614,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1002 24),(R (R Z4800 u8 8) u72 72),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R (R Z1760 u97 97) u106 106),Z6014,(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,⟨(R u113 Z2719 113),Z6901,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3883,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1195 u88 88),(R (R (R Z4887 u8 8) u72 72) u106 106),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 (R u99 Z2009 99) 103),Z6182,(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨(R u24 Z2856 24),Z7345,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u12 Z522 12),Z4262,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1370,Z5357,Z1370,Z1370⟩,⟨(R u109 Z2322 109),Z6418,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3085 124),Z7804,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4602,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1499 93),(R Z5591 u106 106),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6682,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3314⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1031,(R (R (R Z4819 u8 8) u72 72) u106 106),Z1031,Z1031⟩,⟨(R u44 Z1832 44),Z6050,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2764,Z7011,Z2764,Z2764⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4006 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z5093,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u103 Z2059 103),Z6226,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u49 Z2895 49),Z7512,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z567 12),Z4334,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1406,Z5404,Z1406,Z1406⟩,⟨(R u109 Z2357 109),Z6502,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z908,Z4702,Z908,Z908⟩,⟨(R u93 Z1532 93),Z5666,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2553 113),Z6721,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3799,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1091,(R (R Z4839 u8 8) u72 72),Z1091,Z1091⟩,⟨Z1863,Z6094,Z1863,Z1863⟩,⟨Z2783,Z7207,Z2783,Z2783⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4046 u8 8) u72 72),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1316,Z5223,Z1316,Z1316⟩,⟨(R u44 Z2152 44),Z6274,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z2972 u60 60),(R Z7563 u64 64),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4414,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u12 Z1427 12),Z5454,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6546,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3208⟩,⟨⟨Z936,(R (R Z4763 u8 8) u72 72),Z936,Z936⟩,⟨(R u93 Z1580 93),(R Z5773 u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z6793,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3850,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1145 u88 88),(R (R Z4859 u8 8) u72 72),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1953,Z6146,Z1953,Z1953⟩,⟨(R u103 Z2827 103),Z7269,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u12 Z471 12),Z4186,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1346,(R Z5320 u106 106),Z1346,Z1346⟩,⟨(R u44 (R u12 Z2255 12) 44),Z6370,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨(R u124 Z3031 124),Z7725,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z747 u16 16),Z4494,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1483 29),Z5522,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2492 49),Z6614,(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R u124 Z3295 124)⟩,⟨⟨Z985,(R (R Z4782 u8 8) u72 72),Z985,Z985⟩,⟨(R u80 Z1648 80),Z5966,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u124 Z2659 124),Z6842,(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3620,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1006 24),(R (R Z4804 u8 8) u72 72),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u103 (R u99 Z1796 99) 103),Z6022,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨Z2736,Z6912,Z2736,Z2736⟩⟩,⟨⟨Z264,(R (R Z3978 u8 8) u72 72),Z264,Z264⟩,⟨(R Z1199 u88 88),(R (R Z4892 u8 8) u72 72),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u103 (R u99 Z2021 99) 103),Z6192,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨Z2869,(R Z7361 u64 64),Z2869,Z2869⟩⟩,⟨⟨Z550,Z4278,Z550,Z550⟩,⟨Z1381,Z5373,Z1381,Z1381⟩,⟨(R u109 Z2326 109),Z6430,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3093 124),Z7808,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4654 u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1504 29),Z5608,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2525 49),Z6692,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1038 u88 88),(R (R Z4825 u8 8) u72 72),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u44 Z1836 44),Z6062,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2771,Z7087,Z2771,Z2771⟩⟩,⟨⟨Z298,(R (R Z4011 u8 8) u72 72),Z298,Z298⟩,⟨(R u24 (R Z1227 u8 8) 24),Z5106,(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨Z2067,Z6238,Z2067,Z2067⟩,⟨(R u113 Z2933 113),(R Z7521 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u44 (R u12 Z575 12) 44),Z4362,(R u44 (R u12 Z575 12) 44),(R u44 (R u12 Z575 12) 44)⟩,⟨Z1410,Z5420,Z1410,Z1410⟩,⟨(R u109 Z2364 109),Z6514,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3175⟩,⟨⟨Z923,Z4730,Z923,Z923⟩,⟨(R u93 Z1536 93),Z5708,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2557 113),(R Z6747 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3813,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1101,(R (R Z4844 u8 8) u72 72),Z1101,Z1101⟩,⟨(R u109 Z1905 109),Z6106,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2787,Z7224,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z408 1),Z4130,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1324,Z5268,Z1324,Z1324⟩,⟨(R u99 Z2229 99),Z6282,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R u124 Z2985 124),Z7606,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R Z695 u16 16),Z4434,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u124 Z1443 124),(R Z5466 u106 106),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6554,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,(R Z3235 u64 64)⟩,⟨⟨Z958,(R (R Z4768 u8 8) u72 72),Z958,Z958⟩,⟨(R u93 Z1590 93),(R Z5800 u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2614 113),Z6801,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3489⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3861,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u24 Z1149 24),(R (R Z4864 u8 8) u72 72),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1966,Z6154,Z1966,Z1966⟩,⟨Z2831,Z7285,Z2831,Z2831⟩⟩,⟨⟨Z491,Z4202,Z491,Z491⟩,⟨Z1350,Z5328,Z1350,Z1350⟩,⟨(R u45 Z2299 45),Z6382,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3035 124),Z7742,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u80 Z756 80),Z4514,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1487 93),Z5533,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2499 49),Z6624,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3299⟩,⟨⟨(R u24 Z990 24),(R (R Z4786 u8 8) u72 72),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5978,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u124 Z2669 124),Z6857,(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3572,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z995 24),(R (R (R Z4792 u8 8) u72 72) u106 106),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1734,Z5992,Z1734,Z1734⟩,⟨Z2677,(R Z6873 u64 64),Z2677,Z2677⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3875,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1161,(R (R Z4871 u8 8) u72 72),Z1161,Z1161⟩,⟨Z1972,Z6164,Z1972,Z1972⟩,⟨Z2841,Z7314,Z2841,Z2841⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4230,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1356,Z5336,Z1356,Z1356⟩,⟨(R u109 Z2315 109),Z6396,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3043,Z7756,Z3043,Z3043⟩⟩,⟨⟨(R u80 Z807 80),Z4534,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1492 93),Z5547,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2510 113),Z6660,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3304⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3639,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1018,(R (R Z4811 u8 8) u72 72),Z1018,Z1018⟩,⟨(R u103 (R u99 Z1809 99) 103),Z6034,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨Z2749,Z6948,Z2749,Z2749⟩⟩,⟨⟨Z281,(R (R Z3987 u8 8) u72 72),Z281,Z281⟩,⟨(R u24 Z1206 24),(R (R Z4899 u8 8) u72 72),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2042,Z6210,Z2042,Z2042⟩,⟨Z2878,(R Z7394 u64 64),Z2878,Z2878⟩⟩,⟨⟨Z557,Z4306,Z557,Z557⟩,⟨Z1391,Z5380,Z1391,Z1391⟩,⟨(R u45 Z2333 45),Z6440,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7844,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4671 u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1509 29),(R Z5634 u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2530 49),Z6704,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3765,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1044 29),(R (R (R Z4831 u8 8) u72 72) u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u99 Z1848 99),Z6080,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2776,(R Z7169 u64 64),Z2776,Z2776⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z4026 u8 8) u72 72),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u93 Z1286 93),Z5153,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2121 109),Z6252,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2953,Z7542,Z2953,Z2953⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4378,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1415,Z5433,Z1415,Z1415⟩,⟨(R u45 Z2394 45),Z6524,(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R Z3182 u64 64)⟩,⟨⟨Z928,(R (R Z4755 u8 8) u72 72),Z928,Z928⟩,⟨(R u29 Z1557 29),(R Z5734 u106 106),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2577 49),Z6759,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1114,(R (R Z4850 u8 8) u72 72),Z1114,Z1114⟩,⟨Z1931,Z6120,Z1931,Z1931⟩,⟨(R u103 Z2816 103),Z7244,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u65 Z441 65),Z4146,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1331,Z5283,Z1331,Z1331⟩,⟨(R Z2238 u108 108),(R Z6292 u64 64),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3017,Z7689,Z3017,Z3017⟩⟩,⟨⟨Z714,Z4466,Z714,Z714⟩,⟨(R u124 Z1452 124),Z5477,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u80 Z2471 80),Z6564,(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3260⟩,⟨⟨Z968,(R (R Z4773 u8 8) u72 72),Z968,Z968⟩,⟨(R u93 Z1595 93),(R Z5950 u64 64),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2647,Z6812,Z2647,Z2647⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z999,(R (R Z4797 u8 8) u72 72),Z999,Z999⟩,⟨Z1750,Z6008,Z1750,Z1750⟩,⟨(R u113 Z2708 113),(R Z6880 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3880,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1191,(R (R (R Z4883 u8 8) u72 72) u106 106),Z1191,Z1191⟩,⟨Z1976,Z6172,Z1976,Z1976⟩,⟨(R u24 Z2850 24),Z7330,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u12 Z513 12),Z4254,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1360,(R Z5345 u106 106),Z1360,Z1360⟩,⟨(R u109 Z2319 109),Z6408,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3080 124),(R Z7765 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4554,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1496 93),Z5555,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2515 113),Z6674,(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R u124 Z3308 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3691,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1025,(R (R Z4815 u8 8) u72 72),Z1025,Z1025⟩,⟨(R u44 Z1829 44),Z6040,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2757,Z6987,Z2757,Z2757⟩⟩,⟨⟨Z291,(R (R Z3998 u8 8) u72 72),Z291,Z291⟩,⟨(R u24 Z1214 24),Z5078,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R (R Z2054 u8 8) u39 39),Z6218,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R Z2890 u88 88),Z7495,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R Z561 u76 76),Z4322,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1400,Z5388,Z1400,Z1400⟩,⟨(R u45 Z2337 45),(R Z6448 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z904,Z4690,Z904,Z904⟩,⟨(R u93 Z1529 93),Z5659,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2550 113),Z6714,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3353⟩⟩,⟨⟨⟨Z88,Z3793,Z88,Z88⟩,⟨(R u93 Z1077 93),(R (R Z4836 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1856,Z6088,Z1856,Z1856⟩,⟨Z2780,Z7185,Z2780,Z2780⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4034 u8 8) u72 72),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1299 93),Z5213,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u44 Z2138 44),Z6264,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z2969 u60 60),Z7553,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4386,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u12 Z1421 12),Z5439,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6532 u64 64),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3205⟩,⟨⟨Z932,(R (R Z4759 u8 8) u72 72),Z932,Z932⟩,⟨(R u29 Z1567 29),Z5757,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2590 49),Z6771,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3458⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3843,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R Z1142 u88 88),(R (R Z4855 u8 8) u72 72),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1943,Z6132,Z1943,Z1943⟩,⟨(R u103 Z2821 103),(R Z7256 u64 64),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z455,Z4170,Z455,Z455⟩,⟨Z1341,Z5316,Z1341,Z1341⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6360,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨(R u124 Z3028 124),Z7709,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z741,(R Z4486 u106 106),Z741,Z741⟩,⟨(R u29 Z1469 29),(R Z5514 u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2482 u108 108),Z6608,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3292⟩,⟨⟨Z980,(R (R Z4778 u8 8) u72 72),Z980,Z980⟩,⟨(R u80 Z1638 80),Z5960,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2652 u60 60),Z6833,(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3615,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1003,(R (R Z4801 u8 8) u72 72),Z1003,Z1003⟩,⟨(R Z1761 u97 97),Z6016,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2720 113),Z6903,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z244,Z3885,Z244,Z244⟩,⟨(R Z1196 u88 88),(R (R (R Z4888 u8 8) u72 72) u106 106),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 (R u99 Z2010 99) 103),Z6184,(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨(R u24 Z2859 24),Z7348,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z524,Z4266,Z524,Z524⟩,⟨Z1374,Z5359,Z1374,Z1374⟩,⟨(R u109 Z2323 109),Z6420,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3087 124),Z7805,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4618,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1501 29),Z5594,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2522,Z6684,Z2522,Z2522⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3739,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1035,(R (R Z4820 u8 8) u72 72),Z1035,Z1035⟩,⟨(R u44 Z1833 44),Z6052,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2768,Z7029,Z2768,Z2768⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4007 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u24 Z1223 24),Z5098,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨(R u103 Z2061 103),Z6228,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u113 Z2921 113),Z7514,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R Z4342 u106 106),(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨Z1407,Z5408,Z1407,Z1407⟩,⟨(R u109 Z2358 109),Z6504,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z920,Z4706,Z920,Z920⟩,⟨(R u93 Z1533 93),Z5670,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2554 113),Z6723,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3800,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1095,(R (R Z4840 u8 8) u72 72),Z1095,Z1095⟩,⟨(R Z1870 u108 108),(R Z6098 u64 64),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2784,Z7210,Z2784,Z2784⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4047 u8 8) u72 72),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1321,Z5225,Z1321,Z1321⟩,⟨Z2156,Z6276,Z2156,Z2156⟩,⟨(R u124 Z2973 124),(R Z7565 u64 64),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z671,Z4418,Z671,Z671⟩,⟨(R u12 Z1430 12),(R Z5457 u106 106),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 Z2420 109),Z6548,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3209⟩,⟨⟨Z941,(R (R Z4764 u8 8) u72 72),Z941,Z941⟩,⟨(R u93 Z1581 93),Z5784,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2605 113),Z6795,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3465⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3854,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1146,(R (R (R Z4861 u8 8) u72 72) u106 106),Z1146,Z1146⟩,⟨Z1956,Z6148,Z1956,Z1956⟩,⟨Z2828,(R Z7271 u64 64),Z2828,Z2828⟩⟩,⟨⟨(R u12 Z472 12),Z4190,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1347,Z5321,Z1347,Z1347⟩,⟨(R u44 (R u12 Z2257 12) 44),Z6372,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨(R u124 Z3032 124),(R Z7726 u64 64),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R Z748 u16 16),Z4498,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1484 93),Z5526,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2495 49),Z6616,(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R u124 Z3296 124)⟩,⟨⟨Z986,(R (R Z4783 u8 8) u72 72),Z986,Z986⟩,⟨(R u80 Z1651 80),Z5968,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u124 Z2663 124),Z6843,(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3632,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1007 24),(R (R (R Z4806 u8 8) u72 72) u106 106),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u103 (R u99 Z1797 99) 103),Z6024,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨Z2737,(R Z6916 u64 64),Z2737,Z2737⟩⟩,⟨⟨Z267,(R (R Z3979 u8 8) u72 72),Z267,Z267⟩,⟨Z1200,(R (R Z4893 u8 8) u72 72),Z1200,Z1200⟩,⟨(R u103 (R u99 Z2022 99) 103),Z6194,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨Z2871,(R Z7376 u64 64),Z2871,Z2871⟩⟩,⟨⟨Z551,(R Z4286 u106 106),Z551,Z551⟩,⟨Z1383,(R Z5375 u106 106),Z1383,Z1383⟩,⟨(R u109 Z2328 109),Z6432,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3096 124),Z7810,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4658 u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1505 29),(R Z5610 u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2526 49),Z6694,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1039,(R (R Z4826 u8 8) u72 72),Z1039,Z1039⟩,⟨Z1837,Z6064,Z1837,Z1837⟩,⟨Z2772,(R Z7094 u64 64),Z2772,Z2772⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4013 u8 8) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1254,Z5111,Z1254,Z1254⟩,⟨Z2068,Z6240,Z2068,Z2068⟩,⟨(R u113 Z2934 113),Z7523,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z579 12),Z4366,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1411,Z5421,Z1411,Z1411⟩,⟨(R u109 Z2365 109),Z6516,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3176⟩,⟨⟨Z924,(R (R Z4751 u8 8) u72 72),Z924,Z924⟩,⟨Z1553,(R Z5710 u106 106),Z1553,Z1553⟩,⟨(R u113 Z2558 113),Z6748,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3816,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1106 24),(R (R Z4845 u8 8) u72 72),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u109 Z1906 109),Z6108,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2789,Z7238,Z2789,Z2789⟩⟩,⟨⟨(R u1 Z420 1),Z4134,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1327,(R Z5270 u106 106),Z1327,Z1327⟩,⟨(R u99 Z2230 99),Z6284,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u124 Z2987 124),Z7625,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z696,(R Z4442 u106 106),Z696,Z696⟩,⟨Z1444,Z5469,Z1444,Z1444⟩,⟨(R u109 Z2424 109),Z6556,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3237⟩,⟨⟨Z959,(R (R Z4769 u8 8) u72 72),Z959,Z959⟩,⟨(R u93 Z1591 93),Z5803,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z6804,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,Z3491⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3866,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u24 Z1154 24),(R (R Z4866 u8 8) u72 72),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1967,Z6156,Z1967,Z1967⟩,⟨(R u103 Z2832 103),Z7290,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z502,Z4206,Z502,Z502⟩,⟨Z1351,Z5330,Z1351,Z1351⟩,⟨(R u45 Z2300 45),Z6384,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3037,Z7743,Z3037,Z3037⟩⟩,⟨⟨(R u80 Z757 80),(R Z4526 u106 106),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1488 93),(R Z5535 u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2505 49),(R Z6628 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3300⟩,⟨⟨Z991,(R (R Z4787 u8 8) u72 72),Z991,Z991⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5980,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u124 Z2671 124),Z6858,(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3563⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32566 ok32566)
