import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s40115 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326211) (lf 127552879132686) (lf 57349)) (node (lf 3154485291) (lf 136351119769646) (lf 9076689904751377694788) (lf 3154485291)) (node (lf 127008023044231) (lf 9298276011418640646208) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986798663) (lf 12349300792) (lf 7986798663) (lf 7986798663))) (node (node (lf 13490004101) (lf 3178821) (lf 90170020102166) (lf 13490004101)) (node (lf 1080969475564880044) (lf 136355548954736) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 121509793800333) (lf 9372026969911710318676) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057627309) (lf 8559919828922833928200) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11879456909) (lf 3449251) (lf 9076626836764408348708) (lf 11879456909)) (node (lf 135801968418967) (lf 7822320301741961707564) (lf 135801968418967) (lf 135801968418967)) (node (lf 1761367) (lf 1130485979371716622) (lf 1761367) (lf 1761367)) (node (lf 16309182643) (lf 8560181037701221892104) (lf 16309182643) (lf 16309182643))) (node (node (lf 253979) (lf 105562780467216) (lf 12349472824) (lf 253979)) (node (lf 16980091061) (lf 138550545711156) (lf 16980091061) (lf 16980091061)) (node (lf 1826911) (lf 16845553686) (lf 1826911) (lf 1826911)) (node (lf 140204310192311) (lf 8781532961585907662860) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 2483101701) (lf 3162383) (lf 9076536755975767752724) (lf 2483101701)) (node (lf 97318390292645) (lf 112162400469046) (lf 8707800060372300988486) (lf 97318390292645)) (node (lf 57729796874309) (lf 8855392028460266979400) (lf 57729796874309) (lf 57729796874309)) (node (lf 7584161865) (lf 16845930564) (lf 7584161865) (lf 7584161865))) (node (node (lf 112709673787531) (lf 3178841) (lf 7305739397988488773654) (lf 112709673787531)) (node (lf 64324987412517) (lf 7379517371482252951582) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750363153) (lf 747682759421771784) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826438291503) (lf 6124994647185017716744) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1243039678052057092) (lf 94567664025616) (lf 9076843009546522525732) (lf 1243039678052057092)) (node (lf 66524816023607) (lf 7896026214343152943150) (lf 66524816023607) (lf 66524816023607)) (node (lf 1108007568553853078) (lf 1098963530759962638) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104933028083) (lf 134149546344456) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 15101075615) (lf 136349106503696) (lf 1098992670099800144) (lf 15101075615)) (node (lf 12819292335) (lf 9298023804341949300790) (lf 12819292335) (lf 12819292335)) (node (lf 6510321745) (lf 828753601303609382) (lf 6510321745) (lf 6510321745)) (node (lf 8121131065) (lf 792714907807285262) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 13221666949) (lf 3473695) (lf 7674674278363839266836) (lf 13221666949)) (node (lf 8707709976289488437388) (lf 139650862661696) (lf 9003056057440805912656) (lf 8707709976289488437388)) (node (lf 114912455598217) (lf 8855392030659290234956) (lf 114912455598217) (lf 114912455598217)) (node (lf 1925227) (lf 1130537660848177232) (lf 1925227) (lf 1925227))) (node (node (lf 9961448974183116652550) (lf 3228003) (lf 8560226081394077073430) (lf 9961448974183116652550)) (node (lf 134702591025317) (lf 9371864810638310735902) (lf 134702591025317) (lf 134702591025317)) (node (lf 1080987069898653896) (lf 1130534357481406472) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1144045712696983726) (lf 9076536749378697986056) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 47832447049751) (lf 7084261372214724771856) (lf 7231952430489609371686) (lf 47832447049751)) (node (lf 1116998273120780468) (lf 131953073193006) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1549304248956256328) (lf 1130512368053829652) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 9298276040563618513108) (lf 6124994649384040972300) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 125906229502117) (lf 98966650126366) (lf 8560172056890246201400) (lf 125906229502117)) (node (lf 12953526449) (lf 136351656640566) (lf 12953526449) (lf 12953526449)) (node (lf 1990891) (lf 16845684774) (lf 1990891) (lf 1990891)) (node (lf 2089211) (lf 9076536752677232869390) (lf 2089211) (lf 2089211)))) (node (node (node (lf 11208302727) (lf 3522861) (lf 8707908119275567382548) (lf 11208302727)) (node (lf 131404458745999) (lf 1736788) (lf 131404458745999) (lf 131404458745999)) (node (lf 59928820162629) (lf 123159664394326) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792429645) (lf 16846258284) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1224988445433233416) (lf 3342703) (lf 8560036937906308562980) (lf 1224988445433233416)) (node (lf 65424767508519) (lf 95669054717996) (lf 65424767508519) (lf 65424767508519)) (node (lf 7852433477) (lf 882790748511567884) (lf 7852433477) (lf 7852433477)) (node (lf 132507057856689) (lf 1062946278210371592) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 118209782145171) (lf 9297942718657935556624) (lf 114360350015526) (lf 118209782145171)) (node (lf 1466523) (lf 109963242962996) (lf 1466523) (lf 1466523)) (node (lf 1663131) (lf 828747553654112278) (lf 1663131) (lf 1663131)) (node (lf 69826975031351) (lf 882802293383659532) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 126456052433063) (lf 112161729380396) (lf 8707908139066776682552) (lf 126456052433063)) (node (lf 125908377247941) (lf 8855355995265201438784) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241445) (lf 1441915) (lf 15638241445) (lf 15638241445)) (node (lf 14093884496544902398014) (lf 7231952417295469838350) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 155659) (lf 3482023) (lf 792716007721582612) (lf 155659)) (node (lf 11745468587) (lf 105565196386356) (lf 9002947964452679057476) (lf 11745468587)) (node (lf 1035945575462789254) (lf 7822338331533634011208) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15638257863) (lf 936856485035114564) (lf 15638257863) (lf 15638257863))) (node (node (lf 1006739467) (lf 3293509) (lf 7305658333195195957270) (lf 1006739467)) (node (lf 1080969475564863632) (lf 139654620758136) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 8707800064226900869260) (lf 9372062999808240975958) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127393965) (lf 6051171642093026263048) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14026940553) (lf 3391869) (lf 8707745998485074772004) (lf 14026940553)) (node (lf 135801968320663) (lf 8265096202707324796972) (lf 135801968320663) (lf 135801968320663)) (node (lf 7986667543) (lf 96767426281486) (lf 7986667543) (lf 7986667543)) (node (lf 66528306159669) (lf 8560226073697495678984) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1269899) (lf 7527172381168909221904) (lf 1062957276011003972) (lf 1269899)) (node (lf 4362592311) (lf 9298113875234985246772) (lf 4362592311) (lf 4362592311)) (node (lf 8523604055) (lf 882795697320525860) (lf 8523604055) (lf 8523604055)) (node (lf 9372063017957968232630) (lf 9076689873965052117004) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 4630618117) (lf 3457297) (lf 7231871355800711905300) (lf 4630618117)) (node (lf 103915728511141) (lf 131953610063926) (lf 114362497499206) (lf 103915728511141)) (node (lf 57729259970569) (lf 8855401035659521736776) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404873) (lf 1130533262130511942) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 112711552835717) (lf 3342681) (lf 7305793441184017317910) (lf 112711552835717)) (node (lf 64324987297813) (lf 9150404802561591132190) (lf 64324987297813) (lf 64324987297813)) (node (lf 12396644407632368042000) (lf 828747552714588168) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 140203907735787) (lf 7674521149379438624776) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12147925139) (lf 105562780467216) (lf 129753378816036) (lf 12147925139)) (node (lf 8120705081) (lf 105564793733166) (lf 8120705081) (lf 8120705081)) (node (lf 8120885333) (lf 16845488142) (lf 8120885333) (lf 8120885333)) (node (lf 139104664576181) (lf 6789041407241773760524) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 15101075601) (lf 9150539902853831098384) (lf 1071984266475061352) (lf 15101075601)) (node (lf 17114325167) (lf 7896107283534492270646) (lf 17114325167) (lf 17114325167)) (node (lf 123709958095056) (lf 891803996086911014) (lf 123709958095056) (lf 123709958095056)) (node (lf 136905775554745) (lf 6051207674188580175886) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 1006706695) (lf 3195173) (lf 9002839851673342902292) (lf 1006706695)) (node (lf 11142112669538808283150) (lf 117661166649416) (lf 130855843250256) (lf 11142112669538808283150)) (node (lf 936859236700815496) (lf 8855401037858544992332) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906726059) (lf 1130533264412213352) (lf 15906726059) (lf 15906726059))) (node (node (lf 96217938911367) (lf 3178857) (lf 9003056025554968707094) (lf 96217938911367)) (node (lf 134702859460757) (lf 131951999451166) (lf 134702859460757) (lf 134702859460757)) (node (lf 1080987069898621072) (lf 1130538755527983112) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 62129856913489) (lf 7305658325498614562824) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 84023517546408279781031942) (lf 6420241635954756255760) (lf 8707691956389057855526) (lf 84023517546408279781031942)) (node (lf 417835) (lf 7379517383576880857140) (lf 417835) (lf 417835)) (node (lf 1810643) (lf 1130533258775068692) (lf 1810643) (lf 1810643)) (node (lf 9298262528114529304756) (lf 9076473701182937939980) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 125356406571173) (lf 1294366) (lf 9076680890955053170744) (lf 125356406571173)) (node (lf 55531042021381) (lf 9298167919530025418806) (lf 55531042021381) (lf 55531042021381)) (node (lf 7852597349) (lf 108863463579718) (lf 7852597349) (lf 7852597349)) (node (lf 14020088513050675216444) (lf 8560036925811680657422) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 13355835527) (lf 3424567) (lf 129752305074196) (lf 13355835527)) (node (lf 8781505959783715651726) (lf 2031736) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827939109294114947084) (lf 131956428636256) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 110016824868412175078228012) (lf 1130538762373087342) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 79724190736521) (lf 3482023) (lf 91270471270436) (lf 79724190736521)) (node (lf 93694038668630720082395158) (lf 98967589650476) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704470319301) (lf 936833944040112140) (lf 134704470319301) (lf 134704470319301)) (node (lf 1085498367919587504) (lf 7231952413996934955016) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 7896026205551422750854) (lf 7822230214356251344912) (lf 127554489745446) (lf 7896026205551422750854)) (node (lf 2056347) (lf 9150485879449511854132) (lf 2056347) (lf 2056347)) (node (lf 6510321741) (lf 891797948437413910) (lf 6510321741) (lf 6510321741)) (node (lf 136905775538359) (lf 1098975075497836556) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 3825524773) (lf 136350985551916) (lf 127555697705016) (lf 3825524773)) (node (lf 954875284611965060) (lf 131954281152576) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16443547845) (lf 891813891691561016) (lf 16443547845) (lf 16443547845)) (node (lf 1148555360443678910) (lf 7305793436785970806798) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 1204357) (lf 3178761) (lf 6125057704176870785044) (lf 1204357)) (node (lf 15772016811) (lf 116560312827956) (lf 9003056050843736145988) (lf 15772016811)) (node (lf 4899528773) (lf 9298077857433082495048) (lf 4899528773) (lf 4899528773)) (node (lf 16040911015) (lf 1130533261996294212) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624254603) (lf 3227975) (lf 91269531746326) (lf 13624254603)) (node (lf 7717953587) (lf 7895990176750040891422) (lf 7717953587) (lf 7717953587)) (node (lf 1712209) (lf 698136016694919176) (lf 1712209) (lf 1712209)) (node (lf 9298240007368015970476) (lf 8559928836122088685576) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1204243) (lf 3506557) (lf 8707755005684329529380) (lf 1204243)) (node (lf 9076626847213796245654) (lf 9298122878036193493036) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116164759) (lf 1130511268139532302) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528306044981) (lf 8707908112678497615880) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 10551960982613777399822) (lf 112159850332176) (lf 936857585956028486) (lf 10551960982613777399822)) (node (lf 4228309023) (lf 9150593965840568942644) (lf 4228309023) (lf 4228309023)) (node (lf 17114603743) (lf 1130531060825522212) (lf 17114603743) (lf 17114603743)) (node (lf 2039929) (lf 114358605185036) (lf 2039929) (lf 2039929)))) (node (node (node (lf 9463472261) (lf 3162391) (lf 828759098391986196) (lf 9463472261)) (node (lf 130304812916909) (lf 109964048269376) (lf 9076843028238220197958) (lf 130304812916909)) (node (lf 7047028745) (lf 9298276015816687157320) (lf 7047028745) (lf 7047028745)) (node (lf 136904835899593) (lf 1107994370387132486) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 918828891648401546) (lf 3375457) (lf 8781532967083465801750) (lf 918828891648401546)) (node (lf 101716973740197) (lf 9371810767442782191646) (lf 101716973740197) (lf 101716973740197)) (node (lf 132505178579145) (lf 891797947497889800) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203907735727) (lf 82472499068936) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14295408773) (lf 116557896908816) (lf 828759099599945766) (lf 14295408773)) (node (lf 136901614297269) (lf 7527172397661583638574) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510256201) (lf 747682760227078164) (lf 6510256201) (lf 6510256201)) (node (lf 139104933028021) (lf 6124985642184786214924) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 3020201989) (lf 9298122862643030704144) (lf 1071986465498316908) (lf 3020201989)) (node (lf 1441187619047702584) (lf 112162400469046) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 876647) (lf 1130531060959739942) (lf 876647) (lf 876647)) (node (lf 1121531563521933496) (lf 6125057700878335901710) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1543626759) (lf 3162407) (lf 8560172037099036901396) (lf 1543626759)) (node (lf 97318524477583) (lf 139651399532616) (lf 9076897090125446414440) (lf 97318524477583)) (node (lf 1044949476249731208) (lf 9372026965513663807564) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 9224444023324234301610) (lf 1130537662458789992) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 783713206245908618) (lf 3309929) (lf 130851950936086) (lf 783713206245908618)) (node (lf 9002857885867424759956) (lf 7896161313535881281566) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309199059) (lf 1130481581190922252) (lf 16309199059) (lf 16309199059)) (node (lf 1657386792527921232) (lf 9002758780282980319240) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 10671546503) (lf 7895981161854204739600) (lf 8560172046994641551398) (lf 10671546503)) (node (lf 1548459) (lf 7379562419573154644020) (lf 1548459) (lf 1548459)) (node (lf 1827027) (lf 1130537656821645332) (lf 1827027) (lf 1827027)) (node (lf 69827109511271) (lf 6789140486433576091660) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 1368103) (lf 136350046027806) (lf 9002902921859335503928) (lf 1368103)) (node (lf 11953940565910847266820) (lf 109964048269376) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 7315693605) (lf 138004279984232) (lf 7315693605) (lf 7315693605)) (node (lf 139104664527037) (lf 882802293517877262) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 7305658333200028598407) (lf 3350935) (lf 6789140491931134230550) (lf 7305658333200028598407)) (node (lf 97318524526737) (lf 131955623329876) (lf 97318524526737) (lf 97318524526737)) (node (lf 130305886871749) (lf 139654620758136) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127639757) (lf 16375832692) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 97316511015049) (lf 3309941) (lf 1044931881579905060) (lf 97316511015049)) (node (lf 135802102669491) (lf 7379517379178834346028) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510330671253) (lf 1071941932861472780) (lf 121510330671253) (lf 121510330671253)) (node (lf 1085497268139327664) (lf 9002839845076273135624) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1237129) (lf 7379517363785671557136) (lf 135251071254566) (lf 1237129)) (node (lf 8389140541) (lf 8855355988668131672116) (lf 8389140541) (lf 8389140541)) (node (lf 8389369933) (lf 1130531059885998102) (lf 8389369933) (lf 8389369933)) (node (lf 136905775440087) (lf 7305739392490930634764) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 7046897703) (lf 100067235512366) (lf 130854232637496) (lf 7046897703)) (node (lf 1630279) (lf 7896161332227578953792) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 1044936279022436408) (lf 1892455) (lf 1892455)) (node (lf 3162371) (lf 7674737325460087685134) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 80273610948740) (lf 3178765) (lf 7305649324896429572116) (lf 80273610948740)) (node (lf 59926403915789) (lf 138550545711156) (lf 130855037943876) (lf 59926403915789)) (node (lf 57729796874311) (lf 136352864600136) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266164902) (lf 1130537660042870852) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1155085) (lf 3195211) (lf 1044931880640380950) (lf 1155085)) (node (lf 12282388627) (lf 7822230222052832739358) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192781) (lf 698140414741495816) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826572574827) (lf 7231790284410349322248) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14161207443) (lf 3408255) (lf 108862657576996) (lf 14161207443)) (node (lf 35737953558581) (lf 7084369475098456277038) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108007568553951430) (lf 1130531059349127182) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 112434676557187077582389332) (lf 127552476479496) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 8191210140077751713934) (lf 116557896908816) (lf 13288996934) (lf 8191210140077751713934)) (node (lf 8523341855) (lf 7379562420672666271798) (lf 8523341855) (lf 8523341855)) (node (lf 17114587295) (lf 11007123492) (lf 17114587295) (lf 17114587295)) (node (lf 66528440295481) (lf 129751768203276) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 10000375941) (lf 3326231) (lf 1044931880506163220) (lf 10000375941)) (node (lf 8707709976289488486564) (lf 117660629778496) (lf 9076897071433748742214) (lf 8707709976289488486564)) (node (lf 128107132035271) (lf 131955086458956) (lf 128107132035271) (lf 128107132035271)) (node (lf 1080992019110461640) (lf 1044949473161969744) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 17043571204107) (lf 3514795) (lf 8560181045397803286550) (lf 17043571204107)) (node (lf 134702322573461) (lf 9371846796239801221150) (lf 134702322573461) (lf 134702322573461)) (node (lf 132505178579089) (lf 1044920334828765192) (lf 132505178579089) (lf 132505178579089)) (node (lf 9372026984762366017710) (lf 7305649318299359805448) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1237015) (lf 136349106503696) (lf 1044931881714122790) (lf 1237015)) (node (lf 12953526453) (lf 112161863598126) (lf 12953526453) (lf 12953526453)) (node (lf 1549291054145634376) (lf 1130504671472320532) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 139104664461525) (lf 8559955859918876213260) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 55528894341157) (lf 9298275985030361579536) (lf 16376004724) (lf 55528894341157)) (node (lf 175926223028280) (lf 116560447045686) (lf 175926223028280) (lf 175926223028280)) (node (lf 1925349) (lf 1098969578946330662) (lf 1925349) (lf 1925349)) (node (lf 136905574121656) (lf 7305649321597894688782) (lf 136905574121656) (lf 136905574121656)))) (node (node (node (lf 4764917767) (lf 3457321) (lf 108861583835156) (lf 4764917767)) (node (lf 131403519221903) (lf 131955086458956) (lf 135255768875116) (lf 131403519221903)) (node (lf 13758980235) (lf 131955623329876) (lf 13758980235) (lf 13758980235)) (node (lf 68726792478765) (lf 16846225512) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9346855575561) (lf 3162479) (lf 792724804888477732) (lf 9346855575561)) (node (lf 1499191) (lf 9150548917749667250206) (lf 1499191) (lf 1499191)) (node (lf 1089988771796639890) (lf 1130494775330652172) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 132507192074449) (lf 882802293115224072) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14429642887) (lf 6641611572038928285712) (lf 8560181054193896308774) (lf 14429642887)) (node (lf 1564843) (lf 8265006135112823734324) (lf 1564843) (lf 1564843)) (node (lf 1728715) (lf 747682760361295894) (lf 1728715) (lf 1728715)) (node (lf 69826975260759) (lf 90169349013516) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 100617059360903) (lf 98967589650476) (lf 8707800052675719594040) (lf 100617059360903)) (node (lf 112713432342661) (lf 9150485886046581620800) (lf 112713432342661) (lf 112713432342661)) (node (lf 107598678076773038304034852) (lf 138005085290612) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 1139548160517701820) (lf 1062946278613024782) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 9740205138888510980100) (lf 3473729) (lf 8707601875600417259542) (lf 9740205138888510980100)) (node (lf 132503030849681) (lf 131955757547606) (lf 132503030849681) (lf 132503030849681)) (node (lf 114912724033677) (lf 9371909876321398472788) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057823949) (lf 5534653800828964536328) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 114910844559503) (lf 3277175) (lf 7231952429390097743908) (lf 114910844559503)) (node (lf 135802102669479) (lf 9297978762848117375020) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269653364884) (lf 1130538755796418572) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443662547) (lf 8707745983091911983112) (lf 16443662547) (lf 16443662547))) (node (node (lf 1515669) (lf 7896026197850478526480) (lf 1044936280431722552) (lf 1515669)) (node (lf 12953559221) (lf 117659824472116) (lf 12953559221) (lf 12953559221)) (node (lf 14832804045) (lf 1130537656955863062) (lf 14832804045) (lf 14832804045)) (node (lf 140204310421687) (lf 101164465455116) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 7046733833) (lf 1425454) (lf 7674737355146901635140) (lf 7046733833)) (node (lf 1468229559387742214) (lf 9371900858127027437632) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 7047274535) (lf 1130534360702631992) (lf 7047274535) (lf 7047274535)) (node (lf 3260675) (lf 8560226076996030562318) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 129751902421006) (lf 90117)) (node (lf 3020251147) (lf 138550143057966) (lf 108864805060676) (lf 3020251147)) (node (lf 126458200129735) (lf 9372062987713613070400) (lf 126458200129735) (lf 126458200129735)) (node (lf 6912794663) (lf 16845832248) (lf 6912794663) (lf 6912794663))) (node (node (lf 13490069641) (lf 3195205) (lf 792724803948953622) (lf 13490069641)) (node (lf 1080961229026328720) (lf 138554572243056) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 130305886822541) (lf 9372062998708729348180) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590605) (lf 9076428662987640897544) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14026940557) (lf 3187075) (lf 101166076067876) (lf 14026940557)) (node (lf 105015642742935) (lf 9371846803936382615596) (lf 105015642742935) (lf 105015642742935)) (node (lf 7986667603) (lf 738668406630473742) (lf 7986667603) (lf 7986667603)) (node (lf 9224480056519836713138) (lf 9002902895471056437256) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 221203) (lf 7822284257551779889168) (lf 891820490170613828) (lf 221203)) (node (lf 16980091053) (lf 8265096207105371308084) (lf 16980091053) (lf 16980091053)) (node (lf 6510338135) (lf 747687708499165220) (lf 6510338135) (lf 6510338135)) (node (lf 135805189939383) (lf 107761535320076) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 4630585349) (lf 3211535) (lf 90169885884436) (lf 4630585349)) (node (lf 97318390292621) (lf 1490998) (lf 8781587036667273412678) (lf 97318390292621)) (node (lf 44535120437257) (lf 9150539933640156676168) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121032777) (lf 1130517868967493702) (lf 8121032777) (lf 8121032777))) (node (node (lf 112711552835723) (lf 3211609) (lf 8560117995003019984918) (lf 112711552835723)) (node (lf 31339638464533) (lf 100066161770526) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843385361) (lf 1130494775062216712) (lf 62127843385361) (lf 62127843385361)) (node (lf 13503521126143666995246) (lf 792716006916276232) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1243039680132456466) (lf 95667175669776) (lf 127554355527716) (lf 1243039680132456466)) (node (lf 8120639543) (lf 9371765740242601426990) (lf 8120639543) (lf 8120639543)) (node (lf 9076798001593970114710) (lf 1130537656418992142) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641320661) (lf 135249057988616) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1581201) (lf 138548129792016) (lf 1107999869354557520) (lf 1581201)) (node (lf 12819292319) (lf 9371810780636921724982) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457348688) (lf 1130504672680280102) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 8121032761) (lf 6789068429939049660430) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 13221798021) (lf 3490079) (lf 8560117993903508357140) (lf 13221798021)) (node (lf 1433647) (lf 112163608428616) (lf 9076843033735778336848) (lf 1433647)) (node (lf 128106595131529) (lf 9150539935839179931724) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449976939) (lf 1130538760359821392) (lf 7449976939) (lf 7449976939))) (node (node (lf 96216999387275) (lf 3309923) (lf 9076734915458884042774) (lf 96216999387275)) (node (lf 134702591025301) (lf 116558836432926) (lf 134702591025301) (lf 134702591025301)) (node (lf 1008921229187940496) (lf 1098963530357309448) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1974385) (lf 90169080578056) (lf 1974385) (lf 1974385))) (node (node (lf 10256777031044682629126) (lf 86871082516496) (lf 7305739406784581795878) (lf 10256777031044682629126)) (node (lf 516157) (lf 136351119769646) (lf 516157) (lf 516157)) (node (lf 778315) (lf 1130517865612050452) (lf 778315) (lf 778315)) (node (lf 9298276040563618513076) (lf 6789077436038792790028) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 125905692565637) (lf 100066161770526) (lf 8707746009480191049784) (lf 125905692565637)) (node (lf 869299194305118384) (lf 8855392018564662329398) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 133056612319460) (lf 101166882185272) (lf 133056612319460) (lf 133056612319460)) (node (lf 2056435) (lf 90169483231246) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13355786375) (lf 3359023) (lf 9003056024455457079316) (lf 13355786375)) (node (lf 7010555477762724118670) (lf 1753174) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535388872717) (lf 131955757547606) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792233005) (lf 1099009161364930670) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1225023080250851340) (lf 3375473) (lf 8707610890496253411364) (lf 1225023080250851340)) (node (lf 65424767508503) (lf 7084360466799689891884) (lf 65424767508503) (lf 65424767508503)) (node (lf 5704818709) (lf 1130511268005314572) (lf 5704818709) (lf 5704818709)) (node (lf 132507057660081) (lf 1098975075229401096) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 100615985488007) (lf 6715425569931664982032) (lf 8707908129171172032550) (lf 100615985488007)) (node (lf 2056371) (lf 7822320306140008218676) (lf 2056371) (lf 2056371)) (node (lf 9224371956932425629850) (lf 1130504671606538262) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 113038991888536552793096246) (lf 891809492638416908) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 126455515504774) (lf 1409068) (lf 8781695115361749106744) (lf 126455515504774)) (node (lf 117111747289221) (lf 116561118134336) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443613413) (lf 2056368) (lf 16443613413) (lf 16443613413)) (node (lf 14093884496544365527102) (lf 7674674275065304383502) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 1161938600137375748) (lf 3514795) (lf 7674521155976508391444) (lf 1161938600137375748)) (node (lf 11611234443) (lf 109963242962996) (lf 9076734940747651481668) (lf 11611234443)) (node (lf 126458200121478) (lf 7896125307828606435400) (lf 126458200121478) (lf 126458200121478)) (node (lf 15638257831) (lf 1130517868833275972) (lf 15638257831) (lf 15638257831))) (node (node (lf 5033271307) (lf 3342661) (lf 7674593214670058078230) (lf 5033271307)) (node (lf 1466419) (lf 139654889193596) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132620) (lf 9298276029010826690656) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298240007368016167116) (lf 6124958618387998687240) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 114910844559497) (lf 3416479) (lf 8781532974780047196196) (lf 114910844559497)) (node (lf 7010591510958326464662) (lf 8855392013067104190508) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426780905495) (lf 138000521609230) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329415221) (lf 8707800026287440527368) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1302559) (lf 109960827043856) (lf 1071964475265761348) (lf 1302559)) (node (lf 4362592303) (lf 9371900851529957670964) (lf 4362592303) (lf 4362592303)) (node (lf 6376054815) (lf 891802896575283236) (lf 6376054815) (lf 6376054815)) (node (lf 9150697582724241866934) (lf 108861046964236) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 2483200005) (lf 3490065) (lf 7674593213570546450452) (lf 2483200005)) (node (lf 97318390243469) (lf 136351656640566) (lf 8707908146763358076998) (lf 97318390243469)) (node (lf 7047094345) (lf 9150548940839411433544) (lf 7047094345) (lf 7047094345)) (node (lf 136904835915977) (lf 1071965573368102982) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 774698310208405636) (lf 3391835) (lf 7674728322658879438870) (lf 774698310208405636)) (node (lf 93089501971846011145191444) (lf 9371765731446508404766) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12396716465226405969936) (lf 1130504670667014152) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132507192090799) (lf 8559964864919107715080) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14295408787) (lf 109960827043856) (lf 130852890460196) (lf 14295408787)) (node (lf 11511308769138242404404) (lf 8855301942174068244526) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 6510272585) (lf 698140415546802196) (lf 6510272585) (lf 6510272585)) (node (lf 134706483601589) (lf 8559928838321111941132) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 123158188507280) (lf 9298113855443775946768) (lf 1099005864239333480) (lf 123158188507280)) (node (lf 17114325151) (lf 8855337975369133785142) (lf 17114325151) (lf 17114325151)) (node (lf 843877) (lf 1130512369261789222) (lf 843877) (lf 843877)) (node (lf 136905775456441) (lf 7305586271203111387150) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1543577607) (lf 3260709) (lf 101165002326036) (lf 1543577607)) (node (lf 97318524510375) (lf 131954818023496) (lf 134154378182736) (lf 97318524510375)) (node (lf 8560226109437932765320) (lf 9298167931624653324364) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943819) (lf 1071984265065775208) (lf 16040943819) (lf 16040943819))) (node (node (lf 6420178585566483398790) (lf 3211625) (lf 9076843001849941131286) (lf 6420178585566483398790)) (node (lf 134702322458773) (lf 136350046027806) (lf 134702322458773) (lf 134702322458773)) (node (lf 8855446076609772716176) (lf 10402988040) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 62129722695761) (lf 7674593206973476683784) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10671546515) (lf 7527046280379342618640) (lf 9002839861568947552294) (lf 10671546515)) (node (lf 94905178124558540946620442) (lf 7527091336166825705524) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810635) (lf 1071941933398343700) (lf 1810635) (lf 1810635)) (node (lf 9298276040562678857908) (lf 82472767504396) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 125355869642884) (lf 116558836432926) (lf 107764488110136) (lf 125355869642884)) (node (lf 11953940565911115726917) (lf 9150666024534118629430) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 7047258181) (lf 138001998282822) (lf 7047258181) (lf 7047258181)) (node (lf 14020088513050138345532) (lf 8781397854696597929998) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 11208417415) (lf 3277113) (lf 134150351650836) (lf 11208417415)) (node (lf 8781505959783715618958) (lf 2064508) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912724082885) (lf 136355548954736) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104396091627) (lf 15973179502) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9731956877) (lf 3195253) (lf 828759099465728036) (lf 9731956877)) (node (lf 93696104730989123407855654) (lf 7822230229749414133804) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 117112149942421) (lf 1044920335097200652) (lf 117112149942421) (lf 117112149942421)) (node (lf 8892402629997261095088) (lf 7674674271766769500168) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1237141) (lf 9150395787665754980368) (lf 129753513033766) (lf 1237141)) (node (lf 9224227824150015983770) (lf 9298059832039456702516) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389402717) (lf 1130512368188047382) (lf 8389402717) (lf 8389402717)) (node (lf 140204444672231) (lf 1107982274752593932) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 2617548809) (lf 138550008840236) (lf 8781713129760258621496) (lf 2617548809)) (node (lf 1026932878649892996) (lf 136352327729216) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16443547813) (lf 1130512370469748792) (lf 16443547813) (lf 16443547813)) (node (lf 1148555360443547838) (lf 8560172033800502018062) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1138823) (lf 3211529) (lf 792723704303091732) (lf 1138823)) (node (lf 15771984011) (lf 123157382692916) (lf 127556503011396) (lf 15771984011)) (node (lf 57729259987013) (lf 9371864833728054919240) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781959) (lf 1071964473856475204) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476787339) (lf 3260743) (lf 828759098526203926) (lf 11476787339)) (node (lf 12282405043) (lf 9297942726354516951070) (lf 12282405043) (lf 12282405043)) (node (lf 53331750395977) (lf 1130481580922486792) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298226494919463764140) (lf 8781289765007005958152) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1543675923) (lf 3539325) (lf 8781541981979301953572) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 8855446056262632734764) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653068487) (lf 891797947900542990) (lf 135804653068487) (lf 135804653068487)) (node (lf 66528305913909) (lf 8781695088973470040072) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10671546511) (lf 8855355968876922372112) (lf 1044943977013116998) (lf 10671546511)) (node (lf 8523341879) (lf 9298167918430513791028) (lf 8523341879) (lf 8523341879)) (node (lf 15101321375) (lf 1071946881670430756) (lf 15101321375) (lf 15101321375)) (node (lf 66528440393833) (lf 8707908114877520871436) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 10000343173) (lf 3211543) (lf 882802293920530452) (lf 10000343173)) (node (lf 130304007577741) (lf 112163071557696) (lf 127556637229126) (lf 130304007577741)) (node (lf 114912455614661) (lf 9372062992111659581512) (lf 114912455614661) (lf 114912455614661)) (node (lf 136905372803273) (lf 1130538759688732742) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 918828891447050372) (lf 3408225) (lf 9076680872263355498518) (lf 918828891447050372)) (node (lf 134702591025331) (lf 109961766567966) (lf 134702591025331) (lf 134702591025331)) (node (lf 114912724066449) (lf 1130512367248523272) (lf 114912724066449) (lf 114912724066449)) (node (lf 140203773485231) (lf 6125057697579801018376) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14295670933) (lf 117657408552976) (lf 882802295128490022) (lf 14295670933)) (node (lf 12953526455) (lf 109962840309806) (lf 12953526455) (lf 12953526455)) (node (lf 8120967253) (lf 1130494775867523092) (lf 8120967253) (lf 8120967253)) (node (lf 136905641205973) (lf 792714907673067532) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3557072901) (lf 9150593946049359642640) (lf 15839133804) (lf 3557072901)) (node (lf 1441187619047702584) (lf 7822338321638029361206) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 942187) (lf 1130533259983028262) (lf 942187) (lf 942187)) (node (lf 136905708437688) (lf 792723703900438542) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 2617368583) (lf 3211559) (lf 8707745989688981749780) (lf 2617368583)) (node (lf 131403519221927) (lf 1671244) (lf 134155988795496) (lf 131403519221927)) (node (lf 1663051) (lf 9298276018015710412876) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 1108013062084804712) (lf 1941613) (lf 1941613))) (node (node (lf 783713206245908614) (lf 3195245) (lf 9076897045045469675542) (lf 783713206245908614)) (node (lf 9002839869819446395028) (lf 9150539910550412492830) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916691) (lf 698139315498287116) (lf 14295916691) (lf 14295916691)) (node (lf 132507192107241) (lf 9076545756577952743432) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12282224791) (lf 8855211853688846254096) (lf 8707745999584586399782) (lf 12282224791)) (node (lf 1548443) (lf 7527136372163099492404) (lf 1548443) (lf 1548443)) (node (lf 1827019) (lf 1107970730417373204) (lf 1827019) (lf 1827019)) (node (lf 69827109511255) (lf 7231862344203410636812) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 3691372583) (lf 138549069316126) (lf 9076689898154307928120) (lf 3691372583)) (node (lf 11953940565911115702276) (lf 7822320312737077985344) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7852564549) (lf 138004548419692) (lf 7852564549) (lf 7852564549)) (node (lf 1139548161054703836) (lf 891809492772634638) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1122313) (lf 3375425) (lf 7231862349700968775702) (lf 1122313)) (node (lf 132503030849709) (lf 136353669906516) (lf 132503030849709) (lf 132503030849709)) (node (lf 112713566560397) (lf 8855401042256591503444) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127639725) (lf 16846323828) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 114908697059465) (lf 3342709) (lf 1062946280089419812) (lf 114908697059465)) (node (lf 105015777091751) (lf 100067101294636) (lf 105015777091751) (lf 105015777091751)) (node (lf 134704470204565) (lf 1098963530625744908) (lf 134704470204565) (lf 134704470204565)) (node (lf 1990771) (lf 101164197019656) (lf 1990771) (lf 1990771))) (node (node (lf 1515671) (lf 7527091316375616405520) (lf 882806693846089784) (lf 1515671)) (node (lf 4094074925) (lf 9298077846437966217268) (lf 4094074925) (lf 4094074925)) (node (lf 15101305045) (lf 1130533258909286422) (lf 15101305045) (lf 15101305045)) (node (lf 136905775440055) (lf 7674674273965792755724) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 7046750217) (lf 105564793733166) (lf 9076897063737167347768) (lf 7046750217)) (node (lf 1468220762355195910) (lf 8855392024062220468288) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 7449944167) (lf 1130531062167699512) (lf 7449944167) (lf 7449944167)) (node (lf 3187075) (lf 8560181040999756775438) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1089541) (lf 3195149) (lf 8560027921910960783380) (lf 1089541)) (node (lf 11068316684945203691532) (lf 139650057355316) (lf 134153572876356) (lf 11068316684945203691532)) (node (lf 7047028807) (lf 138551887888456) (lf 7047028807) (lf 7047028807)) (node (lf 1908841) (lf 1107993270875504708) (lf 1908841) (lf 1908841))) (node (node (lf 42334217707533) (lf 3539277) (lf 1107982275423682582) (lf 42334217707533)) (node (lf 16308953267) (lf 9150395795362336374814) (lf 16308953267) (lf 16308953267)) (node (lf 53331750395921) (lf 1130485978969063432) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826572574823) (lf 8559955857719852957704) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14161436819) (lf 3506559) (lf 114360215797796) (lf 14161436819)) (node (lf 3825655861) (lf 7379517380278345973806) (lf 3825655861) (lf 3825655861)) (node (lf 999917328870719638) (lf 1130533258372415502) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 112434676557187077582258228) (lf 129751499767816) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1302673) (lf 117657408552976) (lf 1044949474571255888) (lf 1302673)) (node (lf 12953575607) (lf 7822284278442500816950) (lf 12953575607) (lf 12953575607)) (node (lf 1144037465621446814) (lf 16845668388) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 8121147449) (lf 134149814779916) (lf 8121147449) (lf 8121147449)))) (node (node (node (lf 11074117765) (lf 3359007) (lf 11812372500) (lf 11074117765)) (node (lf 8707655931444491223180) (lf 131954281152576) (lf 134153707094086) (lf 8707655931444491223180)) (node (lf 114912455614601) (lf 136353133035596) (lf 114912455614601) (lf 114912455614601)) (node (lf 1117020816129425608) (lf 1130531063778312272) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 25840603766799) (lf 3539297) (lf 9002902903167637831702) (lf 25840603766799)) (node (lf 103916265447589) (lf 112160789856286) (lf 103916265447589) (lf 103916265447589)) (node (lf 132506252353737) (lf 1130531058946473992) (lf 132506252353737) (lf 132506252353737)) (node (lf 1080995317913796782) (lf 8560027915313891016712) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 30238650327059) (lf 138548129792016) (lf 1062946280223637542) (lf 30238650327059)) (node (lf 136902151184565) (lf 8855355985369596788782) (lf 136902151184565) (lf 136902151184565)) (node (lf 1549304248956272724) (lf 882790749048438804) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 139104664461493) (lf 8707529812508821061644) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 55528357404677) (lf 9372062961325334003728) (lf 16510222454) (lf 55528357404677)) (node (lf 175926223011896) (lf 117659958689846) (lf 175926223011896) (lf 175926223011896)) (node (lf 1990885) (lf 1130537658029604902) (lf 1990885) (lf 1990885)) (node (lf 1024123) (lf 8560027918612425900046) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4765048839) (lf 3244331) (lf 8707800032884510294036) (lf 4765048839)) (node (lf 96218744414351) (lf 136353133035596) (lf 135255903092846) (lf 96218744414351)) (node (lf 15772246155) (lf 136353669906516) (lf 15772246155) (lf 15772246155)) (node (lf 68727060930637) (lf 1130534364192292972) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 44531361898509) (lf 3211631) (lf 6789149506826970382372) (lf 44531361898509)) (node (lf 65424767508531) (lf 9298275992726942973982) (lf 65424767508531) (lf 65424767508531)) (node (lf 1744981) (lf 138000521592844) (lf 1744981) (lf 1744981)) (node (lf 132507192074417) (lf 891809492369981448) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14429905047) (lf 6715398548333900709904) (lf 9076689888258703278118) (lf 14429905047)) (node (lf 1564827) (lf 9150449850652492824628) (lf 1564827) (lf 1564827)) (node (lf 2056403) (lf 1130494776001740822) (lf 2056403) (lf 2056403)) (node (lf 69826975260727) (lf 7231871351402665394188) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 127005875364007) (lf 100067101294636) (lf 8781587028970692018232) (lf 127005875364007)) (node (lf 125908377215173) (lf 112163071557696) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906709733) (lf 138005219508342) (lf 15906709733) (lf 15906709733)) (node (lf 9335178535360133824700) (lf 1098975075632054286) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 9731907719) (lf 3506497) (lf 8781388851895389683734) (lf 9731907719)) (node (lf 132504104607917) (lf 136353804124246) (lf 132504104607917) (lf 132504104607917)) (node (lf 121510062301325) (lf 9150593983432754987092) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507057823917) (lf 792710509358055432) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9731940489) (lf 3309943) (lf 7305739405685070168100) (lf 9731940489)) (node (lf 135802102669463) (lf 7822284272944942678060) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098995421161226388) (lf 10403020812) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443662515) (lf 9076680864566774104072) (lf 16443662515) (lf 16443662515))) (node (node (lf 12416360585) (lf 9150404794865009737744) (lf 1062950678941237304) (lf 12416360585)) (node (lf 12953559213) (lf 123157382692916) (lf 12953559213) (lf 12953559213)) (node (lf 16980353237) (lf 1107970730551590934) (lf 16980353237) (lf 16980353237)) (node (lf 135805995245751) (lf 7305793435686459179020) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7046897673) (lf 116559910174766) (lf 8560181070686570725444) (lf 7046897673)) (node (lf 127008023060679) (lf 8855401031261475225664) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986864231) (lf 1130537659237564472) (lf 7986864231) (lf 7986864231)) (node (lf 3285391) (lf 9076734911060837531662) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 6051207677487115059220) (lf 155653)) (node (lf 7181017131) (lf 139649654702126) (lf 8560226106682844512324) (lf 7181017131)) (node (lf 117661167575174) (lf 9372081002112122585152) (lf 117661167575174) (lf 117661167575174)) (node (lf 16040927463) (lf 891820488761327684) (lf 16040927463) (lf 16040927463))) (node (node (lf 900799099506311300) (lf 3227973) (lf 6789149499130388987926) (lf 900799099506311300)) (node (lf 8855301943827497320592) (lf 139654083887216) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8707854109071898132676) (lf 9372081013107238862932) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127590573) (lf 76974940848136) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 114910844559501) (lf 3219847) (lf 7305793448880598712356) (lf 114910844559501)) (node (lf 135802505322663) (lf 8265060173910305767468) (lf 135802505322663) (lf 135802505322663)) (node (lf 7986667591) (lf 738675560569667598) (lf 7986667591) (lf 7986667591)) (node (lf 2007157) (lf 9076689871766028861448) (lf 2007157) (lf 2007157))) (node (node (lf 1302683) (lf 9150449830861283524624) (lf 936856486444400708) (lf 1302683)) (node (lf 1135012671898681516) (lf 8855392017465150701620) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 8523620447) (lf 138000521789476) (lf 8523620447) (lf 8523620447)) (node (lf 9372063017957968363734) (lf 7674737324360576057356) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 1409392645) (lf 3244303) (lf 792724803814735892) (lf 1409392645)) (node (lf 130304007577771) (lf 116560447045686) (lf 9002947965552190685254) (lf 130304007577771)) (node (lf 7047028805) (lf 9298113886230101524552) (lf 7047028805) (lf 7047028805)) (node (lf 108807751488355205487820872) (lf 1044943975603830854) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 95117487743109) (lf 3277145) (lf 9076626829067826954262) (lf 95117487743109)) (node (lf 64325255864357) (lf 7822239229252087496734) (lf 64325255864357) (lf 64325255864357)) (node (lf 62128917192721) (lf 96767426232328) (lf 62128917192721) (lf 62128917192721)) (node (lf 13503584177088541573166) (lf 7231799291609604079624) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 10182981059645083369476) (lf 98965710602256) (lf 8781713118765142343716) (lf 10182981059645083369476)) (node (lf 4362543157) (lf 7379562416274619760686) (lf 4362543157) (lf 4362543157)) (node (lf 6510272597) (lf 1107970730014720014) (lf 6510272597) (lf 6510272597)) (node (lf 136905641320629) (lf 6051171644292049518604) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1843345) (lf 139647641436176) (lf 13960085584) (lf 1843345)) (node (lf 17114325175) (lf 109963377180726) (lf 17114325175) (lf 17114325175)) (node (lf 15101321425) (lf 882796796832153638) (lf 15101321425) (lf 15101321425)) (node (lf 13872496543863466164280) (lf 8707529813608332689422) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 7231862348606289805445) (lf 3522847) (lf 8707691946493453205524) (lf 7231862348606289805445)) (node (lf 61026049777679) (lf 1638472) (lf 127557308317776) (lf 61026049777679)) (node (lf 128107132035209) (lf 9298113888429124780108) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040960235) (lf 13959913552) (lf 16040960235) (lf 16040960235))) (node (node (lf 96216999387271) (lf 3342691) (lf 114359276273686) (lf 96216999387271)) (node (lf 103915996881045) (lf 117658348077086) (lf 103915996881045) (lf 103915996881045)) (node (lf 1080978823225868432) (lf 1130537656016338952) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 62129856946281) (lf 792724803009429512) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10256777044238822162438) (lf 9150296708473952649232) (lf 7674674288259443916838) (lf 10256777044238822162438)) (node (lf 516147) (lf 138550143057966) (lf 516147) (lf 516147)) (node (lf 104576584825608356753915930) (lf 1044920335634071572) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9298276040563618382004) (lf 7305586270103599759372) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 125906229436549) (lf 105563719991326) (lf 8781532985775163473976) (lf 125906229436549)) (node (lf 1613893) (lf 9150539923744552026166) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 138001058758712) (lf 1876069) (lf 1876069)) (node (lf 2056427) (lf 792724803412082702) (lf 2056427) (lf 2056427)))) (node (node (node (lf 10134610055) (lf 3391797) (lf 127553281785876) (lf 10134610055)) (node (lf 8781505959783715651750) (lf 1835104) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928820162573) (lf 136353804124246) (lf 59928820162573) (lf 59928820162573)) (node (lf 110016824881924623630630988) (lf 1130537662861443182) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1225023080250851336) (lf 3408241) (lf 9002758795676143108132) (lf 1225023080250851336)) (node (lf 65424633258007) (lf 7379508371979579588652) (lf 65424633258007) (lf 65424633258007)) (node (lf 7852433429) (lf 891797947766325260) (lf 7852433429) (lf 7852433429)) (node (lf 132506789224625) (lf 1107982274484158472) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 118208171532423) (lf 7084360451406527102992) (lf 9003056034351061729318) (lf 118208171532423)) (node (lf 1400987) (lf 7896107282434980642868) (lf 1400987) (lf 1400987)) (node (lf 1810525) (lf 882790749182656534) (lf 1810525) (lf 1810525)) (node (lf 140204444672243) (lf 936845488912203788) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 126456052375686) (lf 117659287601196) (lf 9003056044246666379320) (lf 126456052375686)) (node (lf 125908377182341) (lf 117660629778496) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906676933) (lf 882806692436803640) (lf 15906676933) (lf 15906676933)) (node (lf 140204310257855) (lf 8781478919489890746382) (lf 140204310257855) (lf 140204310257855))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 8707538824106122330132) (lf 1106053)) (node (lf 15772000427) (lf 112162266251316) (lf 114362363281476) (lf 15772000427)) (node (lf 1646665) (lf 8855355999663247949896) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 1044942876092203076) (lf 16577847527) (lf 16577847527))) (node (node (lf 2885804043) (lf 3162439) (lf 8560036930209727168534) (lf 2885804043)) (node (lf 3691421747) (lf 7527046288075924013086) (lf 3691421747) (lf 3691421747)) (node (lf 8707854107422429315212) (lf 698134917183275016) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007368016167084) (lf 792711608869699592) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14027202705) (lf 3441021) (lf 107763145932836) (lf 14027202705)) (node (lf 9076653869361651925158) (lf 9298113870836938735660) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164807) (lf 828747553117241358) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727597867093) (lf 9076734907762302648328) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10551960965571011592206) (lf 8855337954478412857360) (lf 1107993272284790852) (lf 10551960965571011592206)) (node (lf 4362592287) (lf 9298122882434240004148) (lf 4362592287) (lf 4362592287)) (node (lf 8523603999) (lf 1130512369127571492) (lf 8523603999) (lf 8523603999)) (node (lf 9372063017957162926262) (lf 8560226075896518934540) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 4630683653) (lf 3195157) (lf 8560036929110215540756) (lf 4630683653)) (node (lf 130304007577765) (lf 138550679928886) (lf 8781695123058330501190) (lf 130304007577765)) (node (lf 5436416009) (lf 9371909869724328706120) (lf 5436416009) (lf 5436416009)) (node (lf 136905372803301) (lf 1130534361642156102) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 918813498284261508) (lf 3539291) (lf 8560172038198548529174) (lf 918813498284261508)) (node (lf 93091568025198314593337380) (lf 105563719991326) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12396716473473078722576) (lf 882790748243132424) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 140203907735783) (lf 8707538817509052563464) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 117110136283283) (lf 112159850332176) (lf 134151425392676) (lf 117110136283283)) (node (lf 106115288719541) (lf 9298023799943902789678) (lf 106115288719541) (lf 106115288719541)) (node (lf 8120967255) (lf 1130485979774369812) (lf 8120967255) (lf 8120967255)) (node (lf 139104933028069) (lf 78074720927756) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1351717) (lf 9371900831738748370960) (lf 1108013063494090856) (lf 1351717)) (node (lf 9371810785588483047582) (lf 9150485880549023481910) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 876645) (lf 1130517866820010022) (lf 876645) (lf 876645)) (node (lf 136905641238713) (lf 9076473702282449567758) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 2617319431) (lf 3309861) (lf 7305793440084505690132) (lf 2617319431)) (node (lf 97318524510351) (lf 136352864600136) (lf 135253889826896) (lf 97318524510351)) (node (lf 1044945627757707400) (lf 9150666036628746534988) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943787) (lf 1130534363923857512) (lf 16040943787) (lf 16040943787))) (node (node (lf 711647915559436422) (lf 3228009) (lf 127553416003606) (lf 711647915559436422)) (node (lf 6936804533563976614036) (lf 138549069316126) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839167571) (lf 16845438984) (lf 5839167571) (lf 5839167571)) (node (lf 1657386792662171728) (lf 8560036922513145774088) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 12282159251) (lf 94567664025616) (lf 101166210285606) (lf 12282159251)) (node (lf 1564861) (lf 7822239241346715402292) (lf 1564861) (lf 1564861)) (node (lf 2056413) (lf 1130534358286712852) (lf 2056413) (lf 2056413)) (node (lf 2023543) (lf 6125057699778824273932) (lf 2023543) (lf 2023543))) (node (node (lf 125356406513796) (lf 117658348077086) (lf 7674737348549831868472) (lf 125356406513796)) (node (lf 11953868503918762827780) (lf 9298276005921082507318) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 7852630117) (lf 138002669371472) (lf 7852630117) (lf 7852630117)) (node (lf 114852565098911132447113276) (lf 91268994875406) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13355901063) (lf 3359035) (lf 6125057705276382412822) (lf 13355901063)) (node (lf 8781505959233624260750) (lf 2080894) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323595) (lf 139654083887216) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507057873101) (lf 16846274670) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 97316511015053) (lf 3228021) (lf 882802294994272292) (lf 97316511015053)) (node (lf 93696104730989123407855638) (lf 8264952087519248678956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470319253) (lf 1130531059214909452) (lf 134704470319253) (lf 134704470319253)) (node (lf 1085498367919390896) (lf 8560117987306438590472) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10134659209) (lf 9297969740255699828752) (lf 130853024677926) (lf 10134659209)) (node (lf 4362575925) (lf 9371846808334429126708) (lf 4362575925) (lf 4362575925)) (node (lf 6241820749) (lf 1130517865746268182) (lf 6241820749) (lf 6241820749)) (node (lf 140204444672215) (lf 11812306956) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 7046750245) (lf 139649520484396) (lf 9003074058645175894072) (lf 7046750245)) (node (lf 1026937276696404100) (lf 138551351017536) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15369543845) (lf 936849887965347896) (lf 15369543845) (lf 15369543845)) (node (lf 1148555359906676926) (lf 8781532962685419290638) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 1204359) (lf 3260681) (lf 6789140490831622602772) (lf 1204359)) (node (lf 1053937981860438154) (lf 131953475846196) (lf 9003074065242245660740) (lf 1053937981860438154)) (node (lf 40136939708425) (lf 117661166649416) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 1130534361507938372) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624270987) (lf 3293511) (lf 882802294054748182) (lf 13624270987)) (node (lf 12148170899) (lf 9371729702649489375262) (lf 12148170899) (lf 12148170899)) (node (lf 62127843418185) (lf 698139315229851656) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298240007367613317292) (lf 9076437670186895654920) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14161191059) (lf 3359103) (lf 9002902910864219226148) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 9298167914032467279916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122609976533143) (lf 936833944174329870) (lf 122609976533143) (lf 122609976533143)) (node (lf 68727329300533) (lf 9003056017858387312648) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 14966579351) (lf 9150503874056812068880) (lf 1062958375522631750) (lf 14966579351)) (node (lf 4228243487) (lf 9298239976024551850036) (lf 4228243487) (lf 4228243487)) (node (lf 17114587351) (lf 1098968479434702884) (lf 17114587351) (lf 17114587351)) (node (lf 8121147509) (lf 9076842996352382992396) (lf 8121147509) (lf 8121147509)))) (node (node (node (lf 11074084997) (lf 3277079) (lf 891809493175287828) (lf 11074084997)) (node (lf 130303739076749) (lf 1572928) (lf 129755660517446) (lf 130303739076749)) (node (lf 128106595147973) (lf 117661435084876) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150666052579048063176) (lf 13288824902) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 918828891648401540) (lf 3473761) (lf 107762206408726) (lf 918828891648401540)) (node (lf 99517816152213) (lf 7822320294045380313118) (lf 99517816152213) (lf 99517816152213)) (node (lf 132506252353741) (lf 936833943771676680) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203773452463) (lf 792723703497785352) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117110136283269) (lf 123154966773776) (lf 891809494383247398) (lf 117110136283269)) (node (lf 136902151184567) (lf 7822320302841473335342) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120967241) (lf 138000521658388) (lf 8120967241) (lf 8120967241)) (node (lf 136905641205941) (lf 6789068428839538032652) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 6778429477) (lf 9298167898639304491024) (lf 1108016362028974190) (lf 6778429477)) (node (lf 1441187619047702584) (lf 8855355989767643299894) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1594336947366314084) (lf 1071947981182058534) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 1121531563521933496) (lf 6789140487533087719438) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 4764852231) (lf 3260711) (lf 8781532965983954173972) (lf 4764852231)) (node (lf 105015240155279) (lf 116561923440716) (lf 135255500439656) (lf 105015240155279)) (node (lf 1486246156249423882) (lf 9372062994310682837068) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 68727060930667) (lf 1130538761970434152) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 783713206178758790) (lf 3244397) (lf 134150485868566) (lf 783713206178758790)) (node (lf 9002857884217955877012) (lf 9298113863140357341214) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309215443) (lf 1130484879725854732) (lf 16309215443) (lf 16309215443)) (node (lf 132507192107217) (lf 91268592222216) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14429708439) (lf 9150359758868735950864) (lf 8781532975879558823974) (lf 14429708439)) (node (lf 2056381) (lf 105565196386356) (lf 2056381) (lf 2056381)) (node (lf 2056415) (lf 16845537300) (lf 2056415) (lf 2056415)) (node (lf 69827109511223) (lf 7305649320498383061004) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 6912663591) (lf 139648580960286) (lf 108863999754296) (lf 6912663591)) (node (lf 117111747322053) (lf 7896107289032050409536) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564517) (lf 130853695873134) (lf 7852564517) (lf 7852564517)) (node (lf 1139548161054703804) (lf 936845489046421518) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 4899020805) (lf 3408193) (lf 7305649325995941199894) (lf 4899020805)) (node (lf 106114751783057) (lf 138552693194836) (lf 106114751783057) (lf 106114751783057)) (node (lf 130305886871693) (lf 9150548947436481200212) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307900154029) (lf 16510050422) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11879456911) (lf 3211639) (lf 1107982276363206692) (lf 11879456911)) (node (lf 135802505339063) (lf 7822239236948668891180) (lf 135802505339063) (lf 135802505339063)) (node (lf 1098999269653364932) (lf 1130537656284774412) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7986913395) (lf 7305793433487435923464) (lf 7986913395) (lf 7986913395))) (node (node (lf 12416376969) (lf 100065222246416) (lf 891813893100847160) (lf 12416376969)) (node (lf 8389107765) (lf 9371864822732938641460) (lf 8389107765) (lf 8389107765)) (node (lf 15101305037) (lf 1130534358420930582) (lf 15101305037) (lf 15101305037)) (node (lf 136905775308983) (lf 8707691942095406694412) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 3825508361) (lf 109962840309806) (lf 134152767569976) (lf 3825508361)) (node (lf 1468229558448218118) (lf 9150539929242110165056) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 7986815079) (lf 1130533261190987832) (lf 7986815079) (lf 7986815079)) (node (lf 3195139) (lf 9076689875064563744782) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 872488965) (lf 3293453) (lf 8707601874500905631764) (lf 872488965)) (node (lf 11068532865973856059428) (lf 105565330604086) (lf 135253084520516) (lf 11068532865973856059428)) (node (lf 4899528713) (lf 139651399532616) (lf 4899528713) (lf 4899528713)) (node (lf 7047258185) (lf 1130538759554515012) (lf 7047258185) (lf 7047258185))) (node (node (lf 81000834017446539126980612) (lf 3178833) (lf 11812388886) (lf 81000834017446539126980612)) (node (lf 1089971177462849682) (lf 9297969747952281223198) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 62127843418129) (lf 738675560167014408) (lf 62127843418129) (lf 62127843418129)) (node (lf 69826572574767) (lf 81372987424776) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7748434236364146507923) (lf 3539327) (lf 8707908128071660404772) (lf 7748434236364146507923)) (node (lf 66524279136309) (lf 7527091332868290822190) (lf 66524279136309) (lf 66524279136309)) (node (lf 1108007568553951382) (lf 1071941932995690510) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 112434528969722038816768052) (lf 9076870015751124008968) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1581215) (lf 123154966773776) (lf 1062963873080770640) (lf 1581215)) (node (lf 12953575599) (lf 8855301946572114755638) (lf 12953575599) (lf 12953575599)) (node (lf 1843297) (lf 96768164585510) (lf 1843297) (lf 1843297)) (node (lf 8121131113) (lf 5534689832924518449166) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 13221601413) (lf 3408159) (lf 7231952420594004721684) (lf 13221601413)) (node (lf 8707709976289488486540) (lf 136352327729216) (lf 135253218738246) (lf 8707709976289488486540)) (node (lf 128106595147913) (lf 138552156323916) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117024664621465800) (lf 1130533262801600592) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 25840603750411) (lf 3162467) (lf 9076689879462610255894) (lf 25840603750411)) (node (lf 134702859493557) (lf 7822338308443889827870) (lf 134702859493557) (lf 134702859493557)) (node (lf 132505178546321) (lf 1130533257969762312) (lf 132505178546321) (lf 132505178546321)) (node (lf 1144046262788374702) (lf 8707601867903835865096) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 47830836371475) (lf 139647641436176) (lf 1107982276497424422) (lf 47830836371475)) (node (lf 16711622837) (lf 117659421818926) (lf 16711622837) (lf 16711622837)) (node (lf 1549304248285167688) (lf 1130511268542185492) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 139104664330421) (lf 8781316788803793485836) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10773348927599370608644) (lf 94568603549726) (lf 7305793459875714990136) (lf 10773348927599370608644)) (node (lf 12953575609) (lf 123157516910646) (lf 12953575609) (lf 12953575609)) (node (lf 1925351) (lf 1130538757541249062) (lf 1925351) (lf 1925351)) (node (lf 1040507) (lf 8781388847497343172622) (lf 1040507) (lf 1040507)))) (node (node (node (lf 9597689991) (lf 3391789) (lf 9002947938064399990804) (lf 9597689991)) (node (lf 131403384971407) (lf 138552156323916) (lf 135256305746036) (lf 131403384971407)) (node (lf 128656552321162) (lf 138552693194836) (lf 128656552321162) (lf 128656552321162)) (node (lf 68727060930605) (lf 1130537662727225452) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 44531361898505) (lf 3244399) (lf 7231871364596804927524) (lf 44531361898505)) (node (lf 34638441930775) (lf 9372062969021915398174) (lf 34638441930775) (lf 34638441930775)) (node (lf 7852433491) (lf 828747552983023628) (lf 7852433491) (lf 7852433491)) (node (lf 132507191877809) (lf 936845488643768328) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 100615985488019) (lf 95667175669776) (lf 108862791794726) (lf 100615985488019)) (node (lf 2056383) (lf 9298023803242437673012) (lf 2056383) (lf 2056383)) (node (lf 1728667) (lf 96767426347030) (lf 1728667) (lf 1728667)) (node (lf 69826975162455) (lf 9076545758776975998988) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 127005338427527) (lf 105564659515436) (lf 9002947957855609290808) (lf 127005338427527)) (node (lf 117111478853765) (lf 7822338327135587500096) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443580645) (lf 1441819) (lf 16443580645) (lf 16443580645)) (node (lf 2089087) (lf 1107982274886811662) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13490004103) (lf 3522881) (lf 9002749780780306956310) (lf 13490004103)) (node (lf 132503030833297) (lf 138552827412566) (lf 132503030833297) (lf 132503030833297)) (node (lf 130306155323533) (lf 9298167936022699835476) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104396091597) (lf 6789032397843495747592) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 97316510998665) (lf 3342711) (lf 8560118002699601379364) (lf 97316510998665)) (node (lf 100617327796375) (lf 8265006130714777223212) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003002017000365523092) (lf 16845471756) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880275) (lf 107761266884616) (lf 16577880275) (lf 16577880275))) (node (node (lf 1515657) (lf 9297978747454954586128) (lf 1098979475960266808) (lf 1515657)) (node (lf 16980123837) (lf 131953475846196) (lf 16980123837) (lf 16980123837)) (node (lf 16980353229) (lf 1130538756467507222) (lf 16980353229) (lf 16980353229)) (node (lf 140204310323415) (lf 8560172032700990390284) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1333122668064718884) (lf 117659421818926) (lf 8707755023276515573828) (lf 1333122668064718884)) (node (lf 118210990497927) (lf 9150548936441364922432) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449927751) (lf 1107986673805738040) (lf 7449927751) (lf 7449927751)) (node (lf 3293443) (lf 114358739402766) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 155655) (lf 3449251) (lf 6124994653782087483412) (lf 155655)) (node (lf 10994736874783114616842) (lf 100067638165556) (lf 8707800059272789360708) (lf 10994736874783114616842)) (node (lf 126457260597382) (lf 112163608428616) (lf 126457260597382) (lf 126457260597382)) (node (lf 16577798375) (lf 1130512371275055172) (lf 16577798375) (lf 16577798375))) (node (node (lf 1138699) (lf 3260741) (lf 7231871356900223533078) (lf 1138699)) (node (lf 1080969475564880016) (lf 138555109113976) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 8117504253868195217548) (lf 9150666042126304673878) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130307497500845) (lf 5534662808028219293704) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11879456905) (lf 3375485) (lf 8560172045895129923620) (lf 11879456905)) (node (lf 135802505322647) (lf 7896161321232462676012) (lf 135802505322647) (lf 135802505322647)) (node (lf 5839052823) (lf 738668412469018638) (lf 5839052823) (lf 5839052823)) (node (lf 68727597867123) (lf 108860778528776) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1269907) (lf 9371810759746200797200) (lf 1044942877501489220) (lf 1269907)) (node (lf 1564735) (lf 9150539922645040398388) (lf 1564735) (lf 1564735)) (node (lf 6510338079) (lf 828752501791981604) (lf 6510338079) (lf 6510338079)) (node (lf 9372063017957968363702) (lf 8560181039900245147660) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 2483134469) (lf 3326223) (lf 6789149498030877360148) (lf 2483134469)) (node (lf 95119232770189) (lf 117659958689846) (lf 9076734941847163109446) (lf 95119232770189)) (node (lf 4899512329) (lf 9371900862525073948744) (lf 4899512329) (lf 4899512329)) (node (lf 136905372803303) (lf 1130531063107223622) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 112711552868493) (lf 3293529) (lf 101165136543766) (lf 112711552868493)) (node (lf 64325255864341) (lf 7896026205547059920926) (lf 64325255864341) (lf 64325255864341)) (node (lf 12396716473473078755400) (lf 138000521560072) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 13503584177088541540398) (lf 7305586267904576503816) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 1243039680132456452) (lf 100065222246416) (lf 9003074047650059616292) (lf 1243039680132456452)) (node (lf 66524816023605) (lf 7527136368864564609070) (lf 66524816023605) (lf 66524816023605)) (node (lf 5839167561) (lf 10403037198) (lf 5839167561) (lf 5839167561)) (node (lf 139104664576213) (lf 792711609138135052) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1843393) (lf 8855391997673941401616) (lf 1062977067220303976) (lf 1843393)) (node (lf 12819226783) (lf 7822320307239519846454) (lf 12819226783) (lf 12819226783)) (node (lf 15101305041) (lf 1130511269750145062) (lf 15101305041) (lf 15101305041)) (node (lf 136905775554793) (lf 81373390077966) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 1105927) (lf 3178789) (lf 8781478922788425629716) (lf 1105927)) (node (lf 61027123585039) (lf 116561655005256) (lf 129756331606096) (lf 61027123585039)) (node (lf 1044949476249747652) (lf 9371900864724097204300) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906726091) (lf 16846028880) (lf 15906726091) (lf 15906726091))) (node (node (lf 96217938911371) (lf 3539301) (lf 8707908120375079010326) (lf 96217938911371)) (node (lf 134702859460773) (lf 123155906297886) (lf 134702859460773) (lf 134702859460773)) (node (lf 1080987069898653840) (lf 1107970729612066824) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 62129856946257) (lf 6789149491433807593480) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10256777044239291965446) (lf 9297870661063897497616) (lf 8560118003799113007142) (lf 10256777044239291965446)) (node (lf 516139) (lf 139649654702126) (lf 516139) (lf 516139)) (node (lf 1827037) (lf 1130531059751780372) (lf 1827037) (lf 1827037)) (node (lf 9150688575524852891828) (lf 8559964867118130970636) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 98967590576260) (lf 112160789856286) (lf 9002893914660080746552) (lf 98967590576260)) (node (lf 46734412161093) (lf 9298113876334496874550) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315726437) (lf 138001864065092) (lf 7315726437) (lf 7315726437)) (node (lf 2072701) (lf 7231871352502177021966) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11208351879) (lf 3424565) (lf 9003074038853966594068) (lf 11208351879)) (node (lf 8781442908838841073806) (lf 1966192) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 59928551661581) (lf 139652339056726) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016382146554406048989228) (lf 1108016360619688046) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1225023080250834952) (lf 3457393) (lf 9076545771971115532324) (lf 1225023080250834952)) (node (lf 65424633159703) (lf 7527082324569524437036) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135043605) (lf 1130512367516958732) (lf 64327135043605) (lf 64327135043605)) (node (lf 1085498367919587536) (lf 11812274184) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 118209782210711) (lf 98965710602256) (lf 9076843010646034153510) (lf 118209782210711)) (node (lf 2056363) (lf 8855337974269622157364) (lf 2056363) (lf 2056363)) (node (lf 6510321749) (lf 1130511268676403222) (lf 6510321749) (lf 6510321749)) (node (lf 136905775538391) (lf 1044931879969292300) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1035927981531652230) (lf 131952938975276) (lf 9076843020541638803512) (lf 1035927981531652230)) (node (lf 1026937276964864197) (lf 123158187999296) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 15906676901) (lf 1130511270958104632) (lf 15906676901) (lf 15906676901)) (node (lf 1148555360443678942) (lf 101164599672846) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 82473304375316) (lf 1138821)) (node (lf 11745452171) (lf 1474612) (lf 8707908145663846449220) (lf 11745452171)) (node (lf 44535120453701) (lf 9150503904843137646664) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911047) (lf 1130531062973005892) (lf 16040911047) (lf 16040911047))) (node (node (lf 9597722763) (lf 3211591) (lf 8781397859094644441110) (lf 9597722763)) (node (lf 3557187603) (lf 95668115193886) (lf 3557187603) (lf 3557187603)) (node (lf 8707854109071898083468) (lf 1130480481410842632) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8855504637150434525356) (lf 6789041405042750504968) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7674638247921714299016) (lf 3473789) (lf 8560181053094384680996) (lf 7674638247921714299016)) (node (lf 9076653869361651925142) (lf 9371900847131911159852) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 118211661586583) (lf 882790748645785614) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727597867061) (lf 114358336749576) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10551960982613777399830) (lf 9150485859658302554128) (lf 13154779204) (lf 10551960982613777399830)) (node (lf 8523358271) (lf 8855446060660679245876) (lf 8523358271) (lf 8523358271)) (node (lf 15101321431) (lf 1044925283906158628) (lf 15101321431) (lf 15101321431)) (node (lf 9372058511608756486326) (lf 9076734909961325903884) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 4630814725) (lf 3277077) (lf 8707610881700160389140) (lf 4630814725)) (node (lf 103915728511117) (lf 139650191573046) (lf 9003056051943247773766) (lf 103915728511117)) (node (lf 57729796874249) (lf 9150666034429723279432) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789388489) (lf 1130537660177088582) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7527046280383705464964) (lf 3318163) (lf 8707745990788493377558) (lf 7527046280383705464964)) (node (lf 93091568025198314593337364) (lf 9150449838557864919070) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709085556937) (lf 1130511267736879112) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192058031) (lf 8781325793804024987656) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12147925125) (lf 1179664) (lf 135250937036836) (lf 12147925125)) (node (lf 12416639157) (lf 9371810776238875213870) (lf 12416639157) (lf 12416639157)) (node (lf 8120885321) (lf 738675560972320788) (lf 8120885321) (lf 8120885321)) (node (lf 139104933028053) (lf 6051198665889813790732) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 3557138469) (lf 9150548910053085855760) (lf 15570698344) (lf 3557138469)) (node (lf 1581121) (lf 9371846809433940754486) (lf 1581121) (lf 1581121)) (node (lf 942181) (lf 1044926383417786406) (lf 942181) (lf 942181)) (node (lf 136905708437736) (lf 82472901722126) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 4764803079) (lf 3326245) (lf 7674728321559367811092) (lf 4764803079)) (node (lf 105015240155303) (lf 138551887888456) (lf 8781713156148537688168) (lf 105015240155303)) (node (lf 1044949476249747592) (lf 9298239989218691383372) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15772246187) (lf 1099005862830047336) (lf 15772246187) (lf 15772246187))) (node (node (lf 783705509597364358) (lf 3260777) (lf 129752439291926) (lf 783705509597364358)) (node (lf 9002857885867424759972) (lf 139648580960286) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430150867) (lf 698136016963354636) (lf 14430150867) (lf 14430150867)) (node (lf 1657386792662138960) (lf 8707610875103090622472) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 14429642899) (lf 7822194185559232315408) (lf 7674728331454972461094) (lf 14429642899)) (node (lf 1548467) (lf 9297978767246163886132) (lf 1548467) (lf 1548467)) (node (lf 1810587) (lf 1098963531162615828) (lf 1810587) (lf 1810587)) (node (lf 69827109511283) (lf 792723703766220812) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1026919682631049348) (lf 131951999451166) (lf 8560181064089500958776) (lf 1026919682631049348)) (node (lf 11953940561512800755716) (lf 7527172407557188288576) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7315693637) (lf 127555161251944) (lf 7315693637) (lf 7315693637)) (node (lf 139104664527069) (lf 828759097989333006) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 13356032135) (lf 3391803) (lf 792723704437309462) (lf 13356032135)) (node (lf 106114751783085) (lf 117661971955796) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912724082829) (lf 138555109113976) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057873069) (lf 1130538762775740532) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9731956873) (lf 3277173) (lf 891809494249029668) (lf 9731956873)) (node (lf 101717107957927) (lf 9297969755648862617644) (lf 101717107957927) (lf 101717107957927)) (node (lf 134705007206597) (lf 1130533258238197772) (lf 134705007206597) (lf 134705007206597)) (node (lf 1085498367650955440) (lf 8707691939896383438856) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12416376981) (lf 7084369458605781860368) (lf 134151559610406) (lf 12416376981)) (node (lf 4362575917) (lf 112162266251316) (lf 4362575917) (lf 4362575917)) (node (lf 8389369941) (lf 1044920335768289302) (lf 8389369941) (lf 8389369941)) (node (lf 140204444672183) (lf 7231952416195958210572) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 3825524745) (lf 98967723868206) (lf 129754720993336) (lf 3825524745)) (node (lf 1026937276964839556) (lf 139650862661696) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 9003074085041038983332) (lf 1130517868027969592) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 9408965512754617893054) (lf 107761669537806) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1204363) (lf 3326217) (lf 7231862348601457147924) (lf 1204363)) (node (lf 1417261) (lf 136351522422836) (lf 129755526299716) (lf 1417261)) (node (lf 5436416071) (lf 131954818023496) (lf 5436416071) (lf 5436416071)) (node (lf 15503777959) (lf 1098986071620747332) (lf 15503777959) (lf 15503777959))) (node (node (lf 7453250302387237781643) (lf 3342663) (lf 936845489583292438) (lf 7453250302387237781643)) (node (lf 16308936883) (lf 98966650126366) (lf 16308936883) (lf 16308936883)) (node (lf 44535388905489) (lf 1130484879457419272) (lf 44535388905489) (lf 44535388905489)) (node (lf 1957999) (lf 792714907404632072) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 3383707) (lf 9076689887159191650340) (lf 12013723795)) (node (lf 1515577) (lf 9298239971626505338924) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 1044920335231418382) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329169461) (lf 9076842994153359736840) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14966579343) (lf 9298077826646756917264) (lf 1098987172541661254) (lf 14966579343)) (node (lf 8523341871) (lf 9298276004821570879540) (lf 8523341871) (lf 8523341871)) (node (lf 14967038111) (lf 1107975678689460260) (lf 14967038111) (lf 14967038111)) (node (lf 8121147497) (lf 127552744914956) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 13221568645) (lf 3293463) (lf 936845489449074708) (lf 13221568645)) (node (lf 6936768500368374268044) (lf 116561118134336) (lf 130855172161606) (lf 6936768500368374268044)) (node (lf 110514274869385) (lf 123158993305676) (lf 110514274869385) (lf 110514274869385)) (node (lf 1117024664621465828) (lf 16845946950) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1171471) (lf 3490145) (lf 7674737329858134196246) (lf 1171471)) (node (lf 134702322573477) (lf 9150485867354883948574) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709085556881) (lf 1130517864806744072) (lf 123709085556881) (lf 123709085556881)) (node (lf 1144046262788374758) (lf 6789140484234552836104) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 954862087049461892) (lf 131951059927056) (lf 936845490657034278) (lf 954862087049461892)) (node (lf 16711622839) (lf 9150485876150976970798) (lf 16711622839) (lf 16711622839)) (node (lf 12691900407449786155080) (lf 828747553519894548) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 136905641074869) (lf 7231790286609372577804) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 29140078338053) (lf 9298239956233342550032) (lf 15973351534) (lf 29140078338053)) (node (lf 175926223028284) (lf 9371864823832450269238) (lf 175926223028284) (lf 175926223028284)) (node (lf 1892581) (lf 1130534359494672422) (lf 1892581) (lf 1892581)) (node (lf 136905708339384) (lf 7231862345302922264590) (lf 136905708339384) (lf 136905708339384)))) (node (node (node (lf 2617434119) (lf 3309863) (lf 8560181044298291658772) (lf 2617434119)) (node (lf 131404458762415) (lf 117661435084876) (lf 134156257230956) (lf 131404458762415)) (node (lf 15772262603) (lf 9372081008709192351820) (lf 15772262603) (lf 15772262603)) (node (lf 68726792478797) (lf 15570526312) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1187857) (lf 3309933) (lf 135249997512726) (lf 1187857)) (node (lf 9002857885867424645268) (lf 9371900839435329765406) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134419) (lf 738675560435449868) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107185) (lf 828759097586679816) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12282159239) (lf 9297933711458680799248) (lf 107763280150566) (lf 12282159239)) (node (lf 1564851) (lf 7822284277342989189172) (lf 1564851) (lf 1564851)) (node (lf 1826971) (lf 738675561106538518) (lf 1826971) (lf 1826971)) (node (lf 66528440148023) (lf 8781388846397831544844) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10847144912193109417990) (lf 95669054717996) (lf 8560226100085774745656) (lf 10847144912193109417990)) (node (lf 125907840344261) (lf 8855337980866691924032) (lf 125907840344261) (lf 125907840344261)) (node (lf 6778560549) (lf 138004682637422) (lf 6778560549) (lf 6778560549)) (node (lf 1139548161054572732) (lf 1044931880103510030) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 4899086345) (lf 3440961) (lf 8560027923010472411158) (lf 4899086345)) (node (lf 132504104607919) (lf 139652204838996) (lf 132504104607919) (lf 132504104607919)) (node (lf 130306155323589) (lf 9298122900026426048596) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104396091621) (lf 16846340214) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14026940559) (lf 3252619) (lf 11812503588) (lf 14026940559)) (node (lf 101717107859607) (lf 9150404810258172526636) (lf 101717107859607) (lf 101717107859607)) (node (lf 990909030104334484) (lf 1107970729880502284) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577896691) (lf 7674728314962298044424) (lf 16577896691) (lf 16577896691))) (node (node (lf 1220745) (lf 7822239221555506102288) (lf 936849889374634040) (lf 1220745)) (node (lf 8389107757) (lf 116560312827956) (lf 8389107757) (lf 8389107757)) (node (lf 16980386013) (lf 1098963531296833558) (lf 16980386013) (lf 16980386013)) (node (lf 140204310421719) (lf 9002839847275296391180) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 7046897701) (lf 112161863598126) (lf 135252279214136) (lf 7046897701)) (node (lf 12027736550504451858438) (lf 9298113881832055013440) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7047274567) (lf 1071957876786708536) (lf 7047274567) (lf 7047274567)) (node (lf 3219847) (lf 108861181181966) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1409359877) (lf 3326221) (lf 9002749779680795328532) (lf 1409359877)) (node (lf 11068532865973856059404) (lf 109963377180726) (lf 8560226107782356140102) (lf 11068532865973856059404)) (node (lf 5436416069) (lf 7896161336625625464904) (lf 5436416069) (lf 5436416069)) (node (lf 8121098345) (lf 13154607172) (lf 8121098345) (lf 8121098345))) (node (node (lf 95117487743115) (lf 3244369) (lf 7231952421693516349462) (lf 95117487743115)) (node (lf 1482805) (lf 7084369466302363254814) (lf 1482805) (lf 1482805)) (node (lf 62128917192777) (lf 1130493675550572552) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826438324271) (lf 6051207670890045292552) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1220629) (lf 86871082516496) (lf 9003056033251550101540) (lf 1220629)) (node (lf 4362543159) (lf 100067235512366) (lf 4362543159) (lf 4362543159)) (node (lf 1108003719927611542) (lf 1130534357884059662) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 112434676557187076642734132) (lf 130851011411976) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1843359) (lf 131951059927056) (lf 1071971072335528016) (lf 1843359)) (node (lf 17114341567) (lf 9150449851752004452406) (lf 17114341567) (lf 17114341567)) (node (lf 6510338129) (lf 138000521805862) (lf 6510338129) (lf 6510338129)) (node (lf 66528306077753) (lf 6051198666989325418510) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 11074183301) (lf 3440927) (lf 7305739396888977145876) (lf 11074183301)) (node (lf 8707709974640019669132) (lf 138551351017536) (lf 8781695128555888640080) (lf 8707709974640019669132)) (node (lf 128107132035269) (lf 139651667968076) (lf 128107132035269) (lf 128107132035269)) (node (lf 1117024664621449416) (lf 1130534362313244752) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 25840603750407) (lf 3195235) (lf 108861718052886) (lf 25840603750407)) (node (lf 101716973625493) (lf 9298077834343338311710) (lf 101716973625493) (lf 101716973625493)) (node (lf 132506252353681) (lf 1071941932593037320) (lf 132506252353681) (lf 132506252353681)) (node (lf 1144046262788341934) (lf 9002749773083725561864) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 47830836371463) (lf 6715326490739862650896) (lf 11812519974) (lf 47830836371463)) (node (lf 16711688377) (lf 123156980039726) (lf 16711688377) (lf 16711688377)) (node (lf 1549304248956272712) (lf 891797948303196180) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 134705544077493) (lf 6051207673089068548108) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 99517413499013) (lf 95668115193886) (lf 7674728341350577111096) (lf 99517413499013)) (node (lf 12953575601) (lf 131953610063926) (lf 12953575601) (lf 12953575601)) (node (lf 1990887) (lf 11141341222) (lf 1990887) (lf 1990887)) (node (lf 2072827) (lf 9002749776382260445198) (lf 2072827) (lf 2072827)))) (node (node (node (lf 10134560903) (lf 3457325) (lf 114359142055956) (lf 10134560903)) (node (lf 131403384938639) (lf 139651667968076) (lf 131403384938639) (lf 131403384938639)) (node (lf 1679437) (lf 139652204838996) (lf 1679437) (lf 1679437)) (node (lf 62129722466349) (lf 15838961772) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 44531361882121) (lf 3285391) (lf 7305658340891777351716) (lf 44531361882121)) (node (lf 31339772698647) (lf 6715398563727063498796) (lf 31339772698647) (lf 31339772698647)) (node (lf 5704933397) (lf 1130504670935449612) (lf 5704933397) (lf 5704933397)) (node (lf 132507057856721) (lf 1044931879700856840) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 118208171532435) (lf 9150368766067990708240) (lf 8560226090190170095654) (lf 118208171532435)) (node (lf 1466539) (lf 7527172400960118521908) (lf 1466539) (lf 1466539)) (node (lf 2056395) (lf 138000521674774) (lf 2056395) (lf 2056395)) (node (lf 69826975162423) (lf 91268860657676) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 100067236438150) (lf 109962706092076) (lf 114361557975096) (lf 100067236438150)) (node (lf 125907571875973) (lf 8265060184905422045248) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638241477) (lf 1441947) (lf 15638241477) (lf 15638241477)) (node (lf 14093884496544902529086) (lf 11812323342) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 9731907717) (lf 3547567) (lf 9076536757075279380502) (lf 9731907717)) (node (lf 864788446912544912) (lf 139652339056726) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 130306960629957) (lf 9150666041026793046100) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091565) (lf 7231754255613330292744) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 114908697043081) (lf 3424633) (lf 9002839860469435924516) (lf 114908697043081)) (node (lf 135801968418983) (lf 7527172396562072010796) (lf 135801968418983) (lf 135801968418983)) (node (lf 1098999269653250196) (lf 698139315632504846) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577880243) (lf 7674737322161552801800) (lf 16577880243) (lf 16577880243))) (node (node (lf 101165137297544) (lf 9371765723749927010320) (lf 1107986675215024184) (lf 101165137297544)) (node (lf 12685058221) (lf 136351522422836) (lf 12685058221) (lf 12685058221)) (node (lf 1135030266232471756) (lf 10403102742) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 140204310323383) (lf 8707745985290935238668) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1400875) (lf 131953073193006) (lf 9002902928456405270596) (lf 1400875)) (node (lf 127007083520135) (lf 8855446067257749012544) (lf 127007083520135) (lf 127007083520135)) (node (lf 7449927719) (lf 1130538758749208632) (lf 7449927719) (lf 7449927719)) (node (lf 3318163) (lf 8707908115977032499214) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p40115 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1aea9e9c6d30c0a1aea970c6d325c14ef69de868aa7a308441b5537da6fa220a9e7c02327754f363059320a797180428283f6a793094c98953c7808205fa9e2c22f04460daa9e1d2b1111d4f062a98484a77f170436053bd8b821d029ddc5d309c20f429dcc7870d66170a290c43726e9147e28f85510a414b7603792dca76f133c28e53b58dee17a42e153b389c60f429d8c3f702864ebe41a8892a75b180428583f68627184c031840886230c441ab8312a75717743d6863aa7531d0414b8694904b23dc41253a78dee1ea43c5483591be20d216bc069080d0b4e16b834f05a54abe03792aea63b05542cb851c95c74c745ae837715c54c761b8836d06de2bba3a5c76f26391d1601d81c68d2b1d2c2dd87448d231a542dc8690a74b12bc2ba848ea7471eec2b8809b26ae198c10f890f10bf23a442f4bf78e1e1c4c5fb486190fe21829d0c4eb0ac54e7e04780aaa73b1bdc3a142f58dee17a43a142f185ea0bc41b5539b87420c2a9ccd39927364e648eb539b8f4249028edd1d723b61b148ec53998f461e748ee40af811e02ba8cfc36b0f1b1bfc14e47898f1216fc3c6519da33a467c362919aa72f18540f35349873a4d229cac0cf0416023c11f49018ae615d41f74869920221a29c9c7870f0a0c2428d5391811e02b29c7c4d10e054e3644788eb920a23aa994c08f019946b699491aca717082c00c53898c060fd28f9c79d0f4647ca9c3c05b07ed4e1642588ef91be23ba9c1c29306d54e0630885c2a6ff0d4c2b14969a6fe25b43868968a6ff1c3c38989aaa6fb2414409537ba6da2272446c88d120620429bcc01526214dde1048262a6eb00dc1f653738b861f0c37e8562a6e3181431b536f869621cc48b886ca54b4a940de48ff87160eca403c80711fd4db6481888ca6d7153c2b08486a6cb1f0c9b253698b9610841e753678d7608241b54225844a0daa9b2c6f90ac54d8e39e87d6a6c305542cb8198816b16641d587ec816302c400780b4a6bf15e41ea8486a6bb1f042ca87810fd54d6e31984b10de122961c588a4a6b31ce439385c2a6af0ddc33187caa6ab0dc42b5858326a7168c9a8c3b7269f22dc45c887a8fb31f041cf85910fd618341be85770fb24d363229340a69716449a25349841209bc13453478f7e15ec39787daa68b1f041cf87eca68715f43ec53418f7e1f5c3ec86f70bc6170a99fc035267b17ac99dc2c103994ce602083e8a66f135c00a851d0a361fde30984068feb002c3fb87f4a66b192c22e532b80da4caa999c7c10eca1fac2a88702a663168c3f1932fa4d222c2996c00125d94cae28b92cca35b45e43cd91aca6531e8c3cb917ea64f0ea43f753258bbe0f9a991c5e10c7120569758814a6430bdc0f2531f866e1eda98ec3a50fd14c6e30b81e2a6331b9421c863ca62f0b2c09b44ef89d213bc2b153158b3a06aa989c60b03c54c4600b80cca61f0a6c1b5530d8af2122a985c7370f694c26149830c914b0dc41db47fb8ff6229429e530794b6026c4f447ef8f821fba982c09b13b521ae46f886aa607010c00c5301899e158a97fc4db0a794bf621a884ea53b179423f83ee9a3f001c000929c905b241441648d992062362478c37903551ffe3ff88f09a3b347c68e8562a5f717b402183eaa5f322bc44452f78dca0a1a94ec125253a14f2424c8a3120a212297ac5010a794bce0c980d0a5e310e4427c609080d200e401884ea5df062404b424f849e092c1b552ed8a7a4a7c1e848cf919e4bae46f88a4a5d3025406652e7854e2e1a96bc60f0c2e099241dd2d710754b9634b8268901f203c41d52e38c160792970c6450d6d4b7e3e081e70c2218543f752dd8c2e101a96dc61503c94b660cf89c4a5af245c45852d5825604c400c52d38dfe1e2a968c5c10e854b3e2bc84f6a59b184c20552cb833a2b1a964d2ab0b454b1e30b840aa58b185c0f352c38aea12bc24352c1899e13f295fc887105f237c41748d591ee235295ec6f70e814aee2ba8486a5734a7c29c529da53a20b295bc577256b0e04959c7bf0fb14ac64828882a55f185c0f252ad91aa23dc442485d92162172407c80f1162168a955d27311654aa644387fb105e0482953c9d5033a2902952c889115e2132951c57d09194a861bd9288a53f220c94ec90511451fa63e087e8a537220c48288caa53306140c480cc964b0e3c1cb8b24a52f1c3c1ba87c8921b238c366486790ce240448652958c1a1ada949c20904c94a4630386348c7f16dc3c3463d8c7a16dc31f49158b7e170435b49098b6e16e435b48e58c1a1e1a402c9090cba201447286d091c7245448b88e291cf04d41f184fe90132024473528fa4d2241a946c31525170d7c1365289841208f2428c85112062202943c4590ac54a163df83830d121f6a941c06501994a0693b83b2905721ec071880b901620aa93fc87510cb242c432527d852649e293dc371149d49e6104837f06d549de939887496370e2c1c48b1a8d7f17a41f646bd8d7a16f435f40d181a2004c06948bd923a21f61d9880d901a21f23f9c7f3117a16d2431c91710c549d626784f8a4e7242c484527180ba0332937c87324db245c41d526b9236210e45c8842a4d3245c48a52678b6a232448188bca4cb0edc1ddc915122e21ca1dcc58715950d0e1dd83430771498e0c08587071a063a930c4570909497e32883650ac5) (ReplayFast.packedGroup 6 0x242e2838509222d211644c88848b43446c04584df02e2018c18988f902ee05f418885a100a2211489090e105ce5292422c90b21f2405488090db0b960b9c422490b83e2437480890e70b960b8c422c50927fd168683b90710b3f07c483644df9216018c47b947c811705c4a518fa91e4a509488d808b1f7652347dc82dd8a0e3052045cfa91a06341c01b94a71f72016428385f707ee223c449883525d63efc2cf85a102ee05f47cf8fb5022600949fa87a302861fd416e853d0116064426f88450a893efe29f85390f3a136c7df54a79f52018c18988f91f823ec417385090f2e2ea46158337062152962848ba8a9475204a1281712236527660a949d293e036c4c581072943141c837549f8a0e3cfaa4ecf5501b6262c08390eea93701840424ab789e61afa550caa106462adaa40c06308094d8e9b191010f2e43f2a12d11b29025094a469499882e3ee2a46c06311ed5096a12806300f652040b8911b2932036c0bb817d291a525c30387a72801526620b8f54a92f521c20b91170a12266aa12d425290223dc88d9495882e43baa49c78b0f0a0e8ca48c5990331523e30285df0dee1e9c31a87850d524ed2a46d48905a6105c7aa9019222a036c1538966a917105ca415425806e5092a44c41721f5521e20b9074a903446ca4080631205521622c92eea907362c6c68562a51b0e849465481a2361014481547fa5620f327a7c0db1e9d51f6215841f220d51ee0488473266951662fb83f48813183c20453e588563eea9dcc46326d14ec63dc86f70f6d4e8e27182a716c54e4e2f283eaa6c71e6c3d19120a6af09e431c4fbf87da17a47df534b8aa213e296cd0f103e2436294bc25324bf18440f1490b883e105c8824905905e002a481c42b082e443a47cc617081123de3048408812f062404b42258bc60892474c60d2771239e30a939281a7019406948df80b24ec2463c5fd0d4523161bb93a291871f1492f48c18bb64f9245cc7bb26ad22de3df93628fb31f649a548af834e4b62456c57911cd06460c081908f9b1eec3e6418f8302063a0c6c18103191f7e3de87de8fc31ef43f048ab8f764a5a3e4c7bb0f911f2e3dd87ca8fc71ef43f1487f884a5162422c87f108921c645c88b6900321c4400482790e2209a40fc871103d205e43888168ffb22bc3fe48a7915e229a44ac8af112920de4578836903b22bc40e485991d22162414c8e910511fe648587f88697242c1a5489f91be23e2103c8f7040d226647b889e88ab241422a481b920a206a3f8c9030fe1176646385d88b6b23142da486f918616d242dc8c10b69151645685448ff322ac2a24455913211521a5c86f0695081e42d820680171fe400547f18fe2002a3fec7fd00152006400800aa8f3183c201541580aa50529f4c41d27d14e3e3e1938ea713016c9c45361830a4d829a1c7bf26854c860359320a8ef182c991411d830e0472381c7c30e051f9e3e087e68fd71f043f547ed8f821fb2328c7c50ca11f5e3df87d68fab1efc3ea47d38f7e1f4a0ccc18503311f6e3df87daa85f184ca1753cd80d64f329f8c06727e14d761d2935c816b1f0405a52c580de4b12942c57d250951d602a805b1f6151ce23c83eaa8e30d7c1ac830ca8df1d5449c546d899e1462069c0d302a6077aa35c14b003151a636186b6a8cf1bdc3c7546585720daa120c06104a2078a11dc23b06a20902a31c7750f69518621b8406a8bf4eec94f8540a8bb1b143125445884a5112a2dc063080d51660169444a8af018ca2ac60f080d514e322868aa7df17949f7527d874249f2a28c06127ad513e22c848a85df0bbc1b548fd8b2a4c9a04bc45903b6094c12582510b86025c241865090731d8c47e8838a89b1fd444748a991520512a25c2f9289318540f0544783ca078c177824ea88b172c9d95443a6ca158c08cc11909b14e86119828889e313c49d0544180d60c2496d543f80da102aa1ec38106d54e5e0358309272d50ee07a80d0a873141c1fb543785ee4abaa1ac06908154f5e30a93d6a867191c2b1543180de4b1a9f6c51327d950be03685170811236e32188bf8d4616d446d8905117d50b62bc84f88013002406053318b0a4cc2a15c39b061d50a630286db0c71509ea05863891a724144695425820e021248bc5d309ce1c72410c9031041237647b88dc90db245c436834a91eb222447a542387820a22a10c113283f138c0168124a83b139429e541b8dee1e12a06d40d282950664388838a82f176c32286d30d1d50562fe83f4a827170435d48fb8c1210f420344ff8eea0c4227dc4fb0a9213fa441c4e3005a14f445188a7120a22bc44188fb07a216bc3b148a9907221c445454118eea147aa07c3f5281b03044128890a81716e435d54098c0e18daa03c5590aa61462a02c35f04c5500e2dd8784a803110c9ee53ff805a138c08983d1028a2204418c90310614fbe01e93eea7fb0b640a253fb9106138c48288a30a814fe63218666a7ef1bfc1b553f5822605129f9c19301994fc61289312a7df120c1f54481890211cc2b153ed8a1a158a9f5c7650b854fa602793caa7cf1bec1b553e58dc218da9f1c2ff060a0daa9f0c4350c7123f643888fc9113241445f85b4844b1a2c34787d104491ffe3ff8888a7bf182421a93dd8bbe18ea9bed37d00f14f6e04780ed019d4f662ed8636a7af0be40f253d58c8a)) (q (ReplayFast.packedGroup 6 0x4b1ca4b4097a236242c06d812100c2041c94b808b081a05c4a528d8b1b1a443c223911320ea3d5401b85f32962445c30a81e303ca0e8417f93c5016202ac1eb8483012e444437985c7290e190c93354b18e9a14243db8c64a95f14243b1490b8242018448592c7221d242e0b881070242018494b808b081a446ca528447222643ec485803713421b2430a899f03c605dc13b82431302528c19284ab12ce117c16994ad8e6e1cd41f7490ba0ea242c4cd54ab80aa50541f9850720f552a627983eea24f449c29e54a78b7a1a2aa52c12100c24b1aa51c5f3113a226446c88cd0d4616b43125489921641d287ac7a30f2e43aca2890f4a03f4a6c3124121a03e04847d953af92124dc280fc12121b2022c2068171203e05f4090906f02ee16842218083271243b4447889111264ac444c92eb0a0e404ca5394a52939407e045812102fa168421e90eea02318142ed86d30c6d04867e1812101161034a44843d0886407c86f90dd00aa05c4836850707e6223c449882d106a05f40bb90db2022508418e93f4a043141c836501fa9120484029808b081a52a49c4888f1122224c9588899106a4bac083808b0886103488d817d02e205dc9d794a5177a1b0c370901f2946129a80fc5330936408c01683cc977b1e4488d8bbd295614e427084e3202a407c3cd85dd28124082a55c4a518c552963c8911b294a12b4361899b177b141c3f290050c0e2ef431b54a9a7f6022aa53c60300a6044c01687f50172237aa52c52d13355226a448120a94711848945497a21e1e8c87d548982fa448c3d19102a8eb11849b44845a6d22114255412181161034090843d088652247d88fb91f6e51d430181711f52141c1fb889325d6525aa4ec4e30a79525e0bb853d09c63e7aa4ac541253e0f32a44c08b0242110c21e840d2912437c86e805502e241b428383f311264bac0bb853d09c64042a44c08b02421034a4494972929526636d9370a92f05c40bb938911264bac84085070a7a138c8115495811610349c48893106a014c22193af82fa05c40bb93af20e6405ca47c50727e9522e2ee86070f4e18daa44c08b02424fee21e9118a5ff0e941b5412182424fec7d852a9a5d6224a7a6d3cb0a0a4aa2274c9150f1d04860458121088e00dc206911b09d2438486f80550bee0fd4449936d25d62324a4390e30bca05c483685072912036c7a6848325fe0fbaa44d0df0a0e041c4cd44e982fa13a2a12c5770fa5449e26d83ef0bca17a480e84e5224d13a6090808b081a509487e910f2712224c41a805302e205dc83b901b0a0e13a2a43c5c70d961892a12c1f122054aa644992eb0a7d048695490e1011610dc86e812102ee4042090c02d10fe138c443882f02e241b40898120a7f73eec0f8817d1f694ee6307840aa55305f4891808b086e4ee40b881f102ee41c480a8113005a21fc27192a8a7cb4fec43f53b9a20e07c487c53afa0e60b7c87c53a38ae613da09ec13d0fe14b2e94f83ca9f7f15d42424c698aa64bba096c12d0239318601493b897cf174c1e84bbf869a0c524cec03709bf177c1f542dd8c0e1eac31d408ba902137c045803102e20b747d48fb90a0e01640bb80fb02fa3e7ca4d8fb51f620b7c30193f5275e0fda274c2df27e90b760b884df290213a40bb808b01f605f4018949b133a0b740b89080977b177c2ee907320fa2dee01693ba933b41d487d90df05be43bc5bd9429222609145d28b33074226725bdd0fb2032177c2ee910509f60b4c9d1911489d313a4030808b006203ec04247e58a0a41fa274c17d2902137c0b8817709d23ed47dd81f11f6113a6274907105ba43ea274c4e9182a1f9428390de8fcb014416f81f1221e406c9c485070b3f224c41a93f489d3167c83b44dfa236137c88d84e92932018c47b93e489d3022c9f7803102e2446c0bb80fb02fa520448194890bbe0fb41f5857908e6526c3f284a10946525427482d309f215442d48b7b177a0c9405d92cb17cd2ef66348b7b167e0c9413b8be689d3446ca40890302e2022c9f780fb0062177c1f683eb0af211cc0be949b0fca1284a4484e929162efc5de819f034e16445569101063e0c445514bbd958e06742cc8be722020c7c1888bbc977f446ca40808b0062240c2ef83eb07da15e423984e9291605c49f780fb02fa526c3f294952852128c2509487031602ec63081a70b2244045df831128f92efe018911b1206526c88083110bbe0fac1f6857908e613a4a45948727de2efc042942500263efc055873704e618f2a3ecb3d02822c7aa12c5bf0e4650025dfc6ed21ea43641738bbe9f7f00c4a4d83110aae1554a44808500260054055829d278a0eb41398b7d064a2fa2630c18b18d231842cd8b3f02821ac41d48bbd133b3efc13647e5a23605f40bb94970fca267296cc5510b511f9648184e92916523c3f29100933b13e42a885a9133614ac4ce51018c0e1e9ca0d47e59206525c30393b50f4e1bdc3f286510f163efe1af830a9a0f259c4d083271301302e14c811c8b434b64875408b811605c488d84df0b423c947db8fa908c63efc7dc8507181605dc7cf84e31a0e307a7dfc06311ee529c7dd45a1a236022c26f81710b4252340bb908100a2446c16e91051eaa4064014808908c6044c27183cd0fe22202683c57909ee156424345a1a236022c26f81710b425272681c061252d) (q (ReplayFast.packedGroup 6 0x191c22e50e3a7520b3275ecebd223a07cc87155878b821d22ac2c5eb039d560e1d495818eda09ae2ca87ea84cf09ac1ac8266aaff1ac4abc55658f025592abed57d16d20c845a4557d864e0c645d6557b8b2255e61d487ecaaef0eccabac3bb0fc155ce2bb92b2aae315ac455556f84022312ab6c4d7023955ae1be92b2aad306bc15555678a921472ab2c15b061d558e1cc858d0fc555862ca9344aabf179c0e5555d8ae21f2aaadc6fd09b14b9605b92e4aab3179c0e4555786920ab2aaac1c90bd6179c3ed54f98b0a53e245cc5711171554e358874aaaa31cc43eb486f83b24e6a3fec7fd10dd553e33d866f0b8555361c7951b8b12546aaa5c38f0fc1552619288fe8d9b1274366554786ea1c5c3e4552b870654aaaa0c0a52a81551619283b2aa871a743f15541813e0062a9fc29305a154f62a9848aaa7717941f65539a5021f22a9bc3b32a6b49dc3e5553389f254c62ac848aaa5f0e0c2bb87d6aa5b04cc27c42af86ea0abc3e4483f90d220faa95c5772a1d54a62f483eaaa4f18440f055258d620ea4132806704d1548e444888eaa4318349a0551f89a60472a8ec1eb2271546e3a987e0aa3308dca8bc5e70399545630f86d0aa27133c28d490d8d3a2432a72c5bb29c95446386870f16c5543e33f92b2aa1b1a04a85c0a70479243648687e289d31834274550987321f84935819090cf184c20142af90ce0abaa83c35f0471541626784f4aa070d6411c55018ade1c343e454ffa51e1f22a7ec7610fc153ee1c994f98eaa1f82a7bc28d10d953d648494c8a9e7182c0f054f18c26516aa77c5eb039153b622e8562a9d713e427a94e980824e4aa73c5e30e8653962e0868aa9c700fc0e354e182721d3418754df8cc63e62a6ec5e10391536e0368404908320a442042ef87420bbc13652ed89c600b497654d98bc2535e01a81caa91b10f4a46543d8e8e1d04149943ca9ab0eac3f554d38b221faaa68c06928a950763ce941c97cf139c5f3412180ce0482a09c5bf2825533e36c8638a99b007c21393b2a99721cc1db54c98c0a18e29f0c5df27c152de2f694b6a95700fca5554c78df60a72a62c5ed00863ef2a61c1e324fa0792a60c03d07d152fe2f6804307dd19363268214a97b045426c54bb8b8216e43a353fd84a24ff2a5cc03f0596444aa5bc04307d94a6e94d83cea96b003c22e53db84a24f6aa59c43328e54fce03293f2a963177c21f9472956f010455b5473807a51ca9f9c0f727e5497e2ef925ea957178497ec2bf03991a9e03792fc8d4b1a942d886a6a94b01b442754a18bae0f3a933c60924cd527e372843f0c71525e09982d0a89b115c32854478c1218e2a1cc293061d4ff607c8282a7f701bca235363820a1b94144526788720b5a7e0c06b1f810bce93394470b6e07340e582b10442093c1b582f303bd499e11482bb038d497e21a83eaa24f007406c9116a24b17f4027801d01be22341fa511780925054446c88d00f1444e2f581cca2230a4c1d0830ea1eb151c28e50ef8b6e101a83fc37f251141ee0538488a0eb04cc93a5071829e0472837c03500c23f02809c5e103953f0630585e11f7b07940f181cd24fa072a7dcc5ed03993ed61ac823c9f5311147cfc6e50c713d5e01b844101093d462f681ca9e9f08ac0e548fb80c623ea797c8830a0e1fee3fd8892977b044c0448025289a220a4d9c02d02262414a1049af80c6213a46ec063087a0212247c03708860212244c4890a96123a463c9af136614944d447e58d021baa090c25f24bd025e28387e481170484030809701164b1c7dc408b812e0484045840d118e3ef42fe81711f5201642838883112620d4030817702fa3e7c7da93f505b20b8c0f286151f81231e030840d0c22079416c817702e23e7c7d480590a0e4fd441a8893110616ac2fb93ff1f76110c7db488380b250e22d6c7210b85167e3cd8882828f1bd49dd8763113e221a04bc121012e018430581e505b2078c121808b088610340bb817d02e2051c9fd80550b3e4f248378f2f2025167e20680550b3e2ef402a840d2956223c44888932562237441a85ad0a0e4fd481145ada0f64014463802d09c616b41e84bbda236129436194ab20ea223c44992b125d62ef429f499b8a0e41c22cfd073202e266c2cf4147828e05c4045808321dd266e2839072828f022c9fd809782fa051c04b805522360fc4090808b081a111c01b899b1e9e43c487a85f707ea224c9b692eb1192521c87985e509060fbc26d8171294214f2797c5070b3f167c1f9499b812e051c04580831336141c0b8906e986b0a4c1664147824201840838177012e0fc494b911b01161034223803702e2051c87748df8c2a078a0a3c0552956224c41a814721fa41dc80d850727ea0b6417181e50c2a44820a3d4ab112620d406d8055186a237c0a393630f46185480a907103ca044c28393fc828f036c61a85f729564db44648893113e4bac41a889111ba521c31285ad0b5e051c12186a320f644942838483224d051e02a81e303be185416c8f2f0a0e051c59ec0bb16793cbe83f87e50ec5237e2fb94ab26da232444888dd1ea2527c79f8f571e5e1e8c089862511be16b405d86a2986b127436586c9224a41ec7ab84830a0e30d2877c99b20eb141c8404d8d85364e3a04bc097294a43ba485c2110b851bce2f187b8812f05f404b812100c2) (ReplayFast.packedGroup 6 0x153c2ae887f09c62204443936d25d632846cb93d7289601bc0338253290637f4a0a8ce8994310c49f487971b1614f4a1b85091aad10be590842f194235846f84ca1995236a465c442f964221140d6955f045a00fc01d800d00864a5c21786e327fa3284adc8c911952325465f8cb90b9621fc3d1842525da2204280936d282a4b1c6584ca19cae07ec700442f908a003494b801b2bd610ba422cd87197232840f88ca8885f10bc4228ded03f638e2422c8451a2e07ec68648458ac2153c2438049108a33ac706846314a5211666781fb19ba379423185cb26f910be667801b196a56e46468cbf08c632e4364842f1089360e11685e70dc2573c3484c9d9b06327465081e919512ef60c48bbca88b36d40f58d929b9f36640f58dbe9b5f36bc6e78cb8a6371ffc48b4dfd9a2e07e46824dc98c22094c9ea4da19ade07e46ab4d879b9237f26c1cd8703ea07bc6c14d879b4207ac6c34df19be207e46c34d6183f635826d7d31b1b5e07ac6c7531b83e607e46c14dfd9be207cc6d04dcf994207b464e4dc983f607bc6d74da983ee07ec64e4d61997207d46c74d5d8dc2182caf04d098312061412880ca977b08cc0554ba78bce08d40e54b2182e205dc5908dce96f3181ca004b21974e35840be8ba7177a0d4c2ab83610aba57a4a4d808500ba018c28d8d5d164234c46d485071b3a583c1668d8305462de2590cd5d0aae157428d817d06c20d6c185836505be07a46fe82631b9234242838b2112f137f62ed836506b60614b0794291a0a09b4a3e8d929abb35640f48d5d2c1e355a5decd61177a57a4a4d4bbd9b4257a45de4d61830e062469bc07d00312ef66b080571a6e155c2ae808500ba018c686851b1bd2141c3018dfd2b824fbc6f68cdd082e2ef26fecd370a9e157427b8de509c6104460f4ba782fa00dc6ef86e126362e9c6b08d371bca368402b84e30102582caf0863d1bd2181c3c884110ff637f298dcddf0dc2176c30580810c712e9e2ae854f006e13dc6ef835306c205f401a82cd00e615842ab835b06164c6c6ab8d2f1b0656e427182df0102582c5d3841129054c6e2ae854f09ee07a46988da50546584a6e7c17d1b9e00d498d94451be2363c0f48daea88b51140fb81f11b0551166c381ed1b414c6e01a80372c2a585c6b08d37001a377c6818df70be600dc6f2801b288a1094440936d1062220c6f4931b255e4b1c12882d90a023434b0cc05127e9585e006803500e607dc6ab8d2f2b72172c3d1842525da140428392c71b1558561a98361059a35146f88d8f054638346a2854f0aba13dcb09c4e31421373e0be8187031258546f88dcf2c1e363c0f496131b5d58566ef817d030e0624b07961503ee07b4b098da0ac2b061c0c48d8703e2360cb09c061003151f6122947d151d58463d59408ac1f00d4aaf560d820e0a22b05c6e10bb6511ab04c60d0d75557e116955eac0f14cc4e856058f361fea98bc4f3262d3e7e2f08f9eac0710541fa560184da0a0aaffc0ff2bfb00c404255fb830e06240378018abf3096406855f78ac2153c0c480b1015600f424255eb84a257aa725d3cd0c16155c2ae806f1c954cee99d81cd2beb0afc27c537d88464df41e755f38b1a0642af5c189030a019c06a4e6b9bbe1b8c73585570a9e061407a85a9035539ae73586e31bbd39ae2ab854f1cd616a4af54e6b9cd657a60838dde9cd7377caf9827d04f233ec7358d26abcb01bc98d4e6babd227e437085610a9e332c72b8e6b048a36fca258e7503f236642f395b10392072c738800d00861e4c0ef84872bca0cc461d485f90be21e2af9cccf125d57c62ab855d2bdf01bc30b94371c97102c68ad3d70a3933a66c981f91c95333e6678ce901b2036c65a4ce9991a03746744ccf9922333c06f8d14abdb09144ae55eb830a06aaaf4c6d71bbd579e6ce81f31b9d579672284631c3d578e4828124abb31914308835b06c2176caec901127021da418755e18bb618e2590cd9d1aba0d6c1b081851b860c2c16f8aa7954e02ec59055c18bca00dc22095c0abbf056c3ba830ea7a719149e94be79c2652ac6fb8be72b62398aa55cd931bee52ac6a555dd8e421c0aaedc15b02fd57662ed83610aba191480885c30f5a1eac38155d799c2339467b8cd3009e138c3fd52d1a5a21a32aeac7ad0c6d574e2599298aba30d4c1b094dd2b6e00fc16855cf86a60d84305863729ba56dc0f28731007e0cc416855a18042007466b4e09807e5682656c6050d6d10be6568429085e3822656ccb5084232b2ae6c5c10d25503e02a940eab971fac35b55c98c8a4e02ae3c2f702d250dc28c55c58bca5702ae1c1bf046d570623b83ea911b22349f455bf8b7a1a4aaded2a5079d56ee2338429079d56e6adc8043006e3272adcccad006a3622adbc18703120062adac38d076922de2bd8381116d1fee28287fb279556ce30b806f298956c616081c8ab5f19b433c85c2ab5b17942f184f4aa6f15aca9b55ab8b2e1dd40b3851c90d321a443b55a98f8a569e3258562ab4b12c41ec845082cb057c0b28018ab47133c27b55a185965612acfc20f04d1567633b866b0b85566e394873b0b8556662df85b70e8d565e22884490c12102aa7cc39329f1565603b80e6ab2718a41fd8446ab2315642a9851cab1f1324244558da2e6109c76b558b8846108478c5589a41a3bf42179212a753)))) (q (q (ReplayFast.packedGroup 6 0x578a678c5870f7a168c99888b10d2e49b49a480b7032133a699787e099c31664a6a4cdd8a8e154466bc7372a59334e0a983a30615331e39887d499870dfca8382ce997f0dc4a804cb18eda1eca650c689268532661d486b10fd132563b593ea99230eac2cc80b50fd61ab49f54c8d8756524223fc47108fe158a5f3c5cb279e1e7480f4bbd887657fa5d3c04129512c862e3945c9367110c4d749178c16526c25c8638920b018430a94c4911b3a347eb81f31f8920562f193bc9003155c1ad87ec8c830034203459f8e5e1f5a075c0eb265113ce21995c4850310cc14042fba5921f2a140c47725f500860108dde835b36740f78dc2809300ec5d340219cbe06b465880211b9e0d6c27980490d2e008437085db06ca0d4c2a7955f045a00fc01d842f0392167c17d86410c6e0cec14482810fae09b434880f926d5190637085db06a6153c2de87d70d19167e2ed822d0392557c006842f00761b841b2835b0c8216f4346868f0e624dac2cf863c8c83176c11681c92abe0034217803b0dc20d941ad95e10c6e1cc4348936b0b3f12ccae9960089e7008437085db1642181cb088637193a1e9caaf803f05f50126370855706b6012432286052b9501260108cb10bb636d4a228e6703d607bcaaf822d085e37dca55801b0392384cad8829f084e398c5f386f50f2a4c6a010ccb10ac2153c6ae80210b3e13cc024806f086a10e4afd8e4b1bee07d46c9803b090e360a279c59f0042176c370860b0c6e32c43a696110f4e1904aaf822d001a5742024c0210b3e38ac5908d5d120a1584af5854f0aae157468e840d196213ccad080488b3f182c94b825300d657640f04049809233c473380d9111913ce2ed86e10c1618dc6ae840d2bd615842ab854f0aba557c116803f085e00340e493c903ca0cc468e8e2b1cce352c7098df70092138cb02402189e6176c370860b0c6e1e446ae840d2bd632c4010955f045a00fc01d842f001a006c0e481e51b060cc422f936b2ba210e43d395d7100234346928d131a1e33fc2fd85050b3d200602480d9224e01e469f8e051026138ca3f40218bb61b8430586371aba57ac65880212c22200403792af0eea102a400c40d164215842ab854f0aba241440a40219b32155c305855d004201bc957840b02b61472010ce350bb61b843058637196257ac6ae81f5164200843c888011a4d24160c48233120a0414224803d090602ca400c04f081a0614893911701ae241467b88011e9a0f0498a490584662ef4058803d08fa1122279cd5d081a182caf58cb10dc2176c16c92af03ca078400682532abe13cc32089051b2e34947188021224e445c67b80d7177924162ed86e11962182c16c81e104a60794006955f09e619042ab855d255e01ac28d86371aba1034af5856106a60d6c2a796110f4e1f5c3f6878f0b821a341198815900207d46829483224e335a400cd0d1bd2449c66e46419b26399c0fa96111bed13ceaf585610aae0b64957860b03c2094c0f2800d2abe011c6ae840d19621b842ed835b0a9e15743a687ef09e634746c98e2b27d2008444b881700f2035c06c8bbd19e113ce30582d903ca01ac02392af09e61d6c6bf85fb0e9a0b8c71a93ad111e380430583610aba57543818d991ce2170c2ea8641111113ce2ab855d0a3613cc71a850b18cd13ce2ab855d0a3635a42828c66885f010caaf42fb96420d4c1b08c9d05a208b4a6e41ad9cbe2c840c38185085e13cc0d685e72abe08b401f95b1001a006c02181c9053e200440a95b91972325466185cb084a4ecc271879d110e20bc97588ef2842245c64c86f5198e0bec97a8168902b205448281731add24160f981731ab1205640a8d451c9e38342e98c8c902b07cc2188d311b7220546d248019cbe13cc2f3822d03920a7c21795b12abe010c01f801b001a00ec0d68b210aae157465095eb27ae147448289b31002345c67f8d211a1e10c440ac815279d26ce6b78d651a5635ec4d98d76900320042848e531c36354c2e58c8da99a205695f9420900320046a9881519ed200602484fb030a32346a28d4f1a76334c21885f50f2e4f3c27081470112222c568813b1001323640a8ceb19e633844d9c4310f2e4f3c37a931a902b012406c80891366383470b8431283a205403c4905803656e464a8c8d19323244a1081130112014448244f389e632c65908cca89e710bc5908daf194236842798cb1001a019c6fe8cbf01ae03645de8cea997f10bc5908daf194236842798cb100de389420e80671bfa363c010911719d21b5c6e44cb1885e2c846d78ca11b4213cc6c780210096155c2ae93d71ca614746588cbf102201e4206841d11f2389265fd36d27d24b1c712400980120512658c42f164236bc6508da109e6035c6848dfd01b203746758e39195308cc23e80b09943061c2ab855d030a01aca2095c689e707e45908daf085e328421884f3001a00f494b8cd719d232a4af88d8a99534494893911b1a0a03e468444f3809607e45908daf085e32842798d2f003e10c42b081870aae153c2ae81892bf60064a4180670bee37f44418897102e01e406b80d9177a335a279c5e5086215840c385570a9e15740c480412bf60064a41806b0bee355c283888311264bac279953b07de11dc22744f389b613cc29e879d1b2932860fc8daf1b1232840bc8d2e994310c40fc85610aae) (q (ReplayFast.packedGroup 6 0x5b461f794bf007a08dab5fc39d2d7d5b3e30886b8ad9b182c31b56cb8cfe1ba2b4ec6072d3a1e1a96dc51f00c24b6ab64c6270f6d5b1e26a87670e4a5682b62c1710a3d5b0ea209116ad8315742ab851aad7f09bc1e1526b873249aab5ec29306154df602f937cad773b9c02e8fdeaceb59d47734f279d1a3c9c06f8fd4ad73329cb5bcdc503f63742b5ac75722fd5ace7468e7b01b63b72b58c6070fdd5a0eb418ed49a4f349c66580d919f55abe7018e5903ee366ab56ce031cb25aae0fd8cccacd759ac7bc56a98c6e4dc430387e8ad4f181c3c340cb80ba021400780caad4b13642b156a389ca33cab24c58b073234840a09648ad1f0e54b4756a1999a07bc6e0569f872e546ab4ec5bb0c6d0ad615a836aad3705c41875699a29a3b540fa90e8ad2f377c93e526b8412098c94980b70d2e49acaf95695aa4e51243f4569380c2237ab48c06103c95a3e34e940d24d749acab1568d8d2e1f7ab45c76f19c15a2627091caad0f0e9c93c4db58cf636d2b2cc3a70d625964a6a56858eea059c18741dfa8924b140ef806b0a3d5a0e76181ed1e3159ce149963924fa1f0cb39568186e21f22b3fc7810fdd59f637087b8acf70e04b2856798e9a3492b3bc67f198d59d67b680d91fbd59ce149927d07421f146f256718d2e1b9ab37c7372cdb04cc1694dc986fe3724166566b81b23bcaa0bd4170f7159a618781530355599e319844eaccb1cc41c087d70a8e1524663833d0cee19ac64a87e70f625684b31c6050b855986340823aacbf019402e817eacbb02ec7ef565b874206140a98cd306d6096c646565987521ad413296578c2a445ab2ac73d1bd14b7e1d585992a4e4b7c88b565386b208fa124c1d1016e0922b28c67d2685593e01e84f6ac9b4b7428f564ba55e147a093c15907fa147a091c82d024e00140915649a4d6063aa70cd2529c2063ab23d4b72c8b15242ac848cac870e9c9b0562582660a54b12564182e232340d555f784e608241d486b12bee3262b1ac38f2c694b96ab192e52be558fe23391beaa7b151ca9e563d8ee658ee3e2820d06d558e61bf81c10e6a0b3aa06c58d281958de34b86eaac6b241c48996339a1a21f2b18c3712bd558be31987b4a8d70544a35562d80ba0212b15c17705a558a639a862d0f71589e0e0873505a558960a5951eac4750bc0bf5621876249bc0c7428b851621b2b0fc395032158760c3829524f156e606495b8ac3706fc09782d2ac2f458486282df23bd58560b88198ac2702ec1ca8e52ac0712c43f25601837e4e42648c0b50d523242affc74105a14ab69568666abef4a4c30a94d4abe315e496455eba4da532aaf4c80d2bc70ca41a155d987aa1222aebc2d32bab352c27d55d3a4de064296fd39725be019c646540b8b6e502aae8c06b03c5573e0e9831f2261572e1eb9330ab8f033413655c586be0d4416755b9818e0062ad8c1290031568614b8702aa6f18c4a9b5573852e559616782d12abb00fc0e555578f96392e7258912aa8f510413648fd8eda23f2aa1c295003154de39a87b0aa1b15e41ea8e0d09e954260e98fc4aa0f025404784869ea31dfc7a854fda662003401b840b089d202e405887aa9ab0994a3f8268a99b115c22c8214a98b153c2b095f7091552ae1d487c10efe1de4a5054a9807a1142a50c90b06d5527e01d9012a92301a4226548380ce4f5aa3fc06703c9517631986eea88b05cc646541d852e0daaa06c0bb03214ff62dd85b70f15449e1bf9126a7f701ac96f53eb838208ea9f2d1a51fbe03740be8ee6a7c33b9c8d793db83e644fa9dec171089d4ece01e83eea75b1bf42e1537f898e46929bec05d19194dae0e9913ea6631144223806308154c6e03081dea5eb036c7b652c987aa1212963c09304294afe6709609016947ce0df823aa24f08e4892c2b106d5445e2cc83ab0fdd407e35a85c29ea31de42e14f4f8d2e1b3a6dcc6631b71399e106944c9cc70e249404e538b160642727c6b3289923161b888b9118a244c1a38e4b901a0eda718c3a306d538ae10686509c4b0c5c1a14e1b80763d3a70bc1411c27162c0c74e0d8ab21212702c65b2ab937f61ea8df7826613ea6f8c7691b4937b61498153061d37a61ea84fa9bcb170c6e7c77303b60c326e4c35f047d370e11d823f04120a1a3b9c7690ee6170a6dcc09b043d36d61bf8273038236a610482389b4b1aac35785c2921b0e5c4864da18f7a4cc269fc57d1a7d2f9e2188be6922f111448b4d9d86e254da6cbc61727f5365602a940c9b2710949f24d8f872e550a590c5f31641362e02796029b130e94ab24d878b1a54226c1c27d2a1935ee2ef949e9aef00b49d94d258b1a3492690c3931a41331e1c08cc69adf019c9ed4bbd80c62ef207cc0f92bf132a60828ca89ad300bca504d658bd656c26b0c56f2a8d356630493e09aaf109c9e74d538bc20732460c60b1181353e3cb91f2974f17a45d34d4b80863d426a2c37d2ae52676221899c91f301bc47c4d3f8f7e11dc235937f256534ee1cc926d24d21634692818f0e9a04e428e4d318ad212642d14d2faaae086a695c913101a2292692c3990fc134862c494fc9a3b1da43b995ae9a2f16441d287ea9a2715d425a85a89a1f0dbc1d84d0d8b1a49b4934818f05c61f82684c73709f1341612f80b499ff1ac405a4cf7863e0d0a072c19110820392679c089004a) (ReplayFast.packedGroup 6 0x64c0bf58298bd21d02c13c35f06a20b52c12c37f0382177411c8cc306be05e416a5139b04a44c489c81fb1d896096c128edf03e23b5ac12c1f303de45e2c11c17d05a5608614a81290239314e2b5856918a5607e2508c10b03b550c1b5581b90e2168ac0cc5bf0b6e1d02725c3711c965a02940ccbf06e24a02c0bc587071a20ee2d1883b03212f4e5e98bf50a622f62554c329063e2aa2557caaf06462a7a598c4a109362cc25e9c5350a662f4ac0ac56b0ad2159c622581385a21bdcaffd6f12bfd4b96934926d041209c41d092e4b02300540068136ae9f1c8cba748bd871e22f4a8d577d8af65df2801c18520060662c07cd4b2ab21d14244567f8a9e59fc010580d835e43da5acc1af16b1602e17f824eb013135c3c657af8bd61d0a5c1cb832f5e2e4a5c1c70f1705601e80087a31fcd467e16f909ca007045c1b543018c9a467a08bc301022d3e667cc80d9200559aeb358fe6a62301949888168aef7003cbbd580582fa3ad2c01c00f001a0332b54c5e12d5160062ca87eca75b4eb42b15027a04e410c0f69014afff17ac2e157fd8d0a5fee39687d4aff3113426457f7a9de55643e957f5873e0df4b5485dd0bb61f521c8c3330785045e08b878c85db0a341c882ecafe7178c3a457f1917a3482bf7c3710632358493b88feafdb1cdca4b57eb873a09bcbd357e982fa1edabf3c1ed1e1150361cb940cafcb165c9db576587425d92589c1af16252e0e3868b82afc753bcaac87d4a58f192496357e186fa5e561cd9794afbf0df42cf57dd848a44fabedc36d076d5f661b887caafa31d9cbe857d78ece135428c57d59dbe106c76d57d38ece1dc4aa757d18ee256babe7c3c7237d5f363099372af9708041b9834a994316fc9df486987063282175c28d07125cac43482eaaf930e0c39087d6af8f0e0c1b557c5812a5ecabe1c4c923495ece2bc848d2f66122abe0c5e90e8d5efe2f3868aaf7b17a4a1e57bb814608fabdcc09508b95ede00b8015019d5ed63b693b6af670f5426457b185ea13e2bd7c71318f95eb637d8742af571e049db57a98e02135c14e57a7867e0f0abd2c3830d125d3494257a38cfe5d343ea471b8eaa1c6ab89c38f2e255e867738f6d01be4692a33c7b728ce1ee2bcfc29d2f3b005c00880acaf3749b493492e4af270db4bc957998e5e4a12156c28d06320ab2bcbc7750f6d5e5619a83c28b3f15ec2cf576baed621cabc9c38f2f230c9c1da578f8cfa1f4abc4d26d24d257ccab180b72f1120ae4158342af1b1c4464a578b88fe13d2388c57d0e215e2634b826caf0f194c38287daaf0b1e2430c57838dee1e1ab3fc6532ad51c46341872d0fa51c261d2967e8b5b15f49a187d70ce21a0c2d645b58e121c442da57818c12170abbfc72f0f715df639787d2aef7003406756e187465b82bbcc6f72b321e1a687c38b1a1d5dde12c82848c9b097432652d18bc64b42bbac29906d55dce01d8d52aee30a6cbb7c723271d5db61259470aed749b4af9576983f245e2bb3c03503995d96936926929c20d7c97257638eea056c27f95e50a3d576625895d8a6bf5c742ac935eaec31c143d9575f8992446abaec7330e46407abadc03502fd5d662ee8748aeaf1ccc3dc57558db602d2972c39925c9385e1c88e16a4ff181c3c7483f83f247a21d8c0431f710bb60a0858b05da20fc0c7416384ee058a156c3b124fe0ab2ba9c1af22055d462ee8742ae9f1ccc2e1574d847a08e4ba5c03b22255d262a98486ae87230c2e156ed8e6215f4ba1471f807600e4166471badda21ca2d7c71f0b5e1c6a7f1cf731dd603647f1421d86de087280fc6b3203d5d1eaba8342ae8b4ca4034805d08955d0e1c095650fb55d06168803f059d5cfe2c68399031d5cf61c0873d0af61f6a686c3991a195cee0bb9734ae7300c4a4d55f3873257cab9bc3e3026a4b3ab9ad70d006a0b32b99c40d1ad15cc62df8636ae5f07c476a572d87f6113ab95c38907615ca63a6962eae4f5aa4b92c5e10bba0b4ab91c697016e099ab90c5c10b7a1e2ab8fc4cf2e3b0f54967571b8bc61a32b8cc1c505a55c5eabc87e90b2a5c5630a878aae2722f43f157118b2a1fba174c83f05d15c3e134826500ce4ca2b86c2cd2de2072ab85c05d26515c262f3868cae0f0a4c39a87251bc94f463e293d0ae0b133c2bc83d509e95c0e1ce83790785058e1ce83c282bb058c0ae8018ae035bf4035826285cb0e4c2c68d2505ca063aa0ec7c328395bfe01c803b05a55bf613482630c220792b59c3812aa14c062bc93008c9b024c3264f27ad663c9c06c80dd1ec95bee2be93430ce25482b7cc6f70c7e1d02b7bc4d70ac55bd61b783b6ade74d943a0568587465a12a70c58d073249b493494e0ade30b342f582d09c630a4c7185565859e179cab254cda99a0daa420c84101c15bbe2be867d0fb55bb69348d24add70e3c1db421b8402086ab74c59703315b9e3b7830eadcb18cc3dc56e38af21212b70c59702ce0662b6fc6130f0d5b7630a8786adb70e7c1e156d983ee44e2763d2c706d53ace7638eb303ee3b32b58c6ad0fd154762a384f6a537156c2a684f6a1e3119c94d4e8f81be3a3a86cc6052d613ad675a90f12a3a3b7a75aceb503e607e486c48cd91aa2332b6bc05d00c2098ab6ac15710dd548667095210169540ea8183c2ada73b9c89f81eb21ed3ad675a81ed1d89))) (q (ReplayFast.packedGroup 6 0x13d2585d11b23b207d47854af58a4a318a4c6caf5131a124c4c94af58942126c60649a79842269c2508af4960f633492b4af58ad63204c718bc292b3177c3d3817709f5253e2988b0a90d76254afe432b86f2620c1e1424783ea43ca071c5db01c646cc3d585e10bb6038cc688f1b31a609d48b540e381c61eac2f085db0c0e1e9c2e286310c5a177cc69865d0346253ca81826f08be0ebc3c8824712b2636c19591031de600bc6b481eb11162bd48a6432b960e2ad46b481f52892221c79082d910d60a941954b079d8644b46ab802303de222c8748af5902e078c023807892b3634c3d387ab0b8a18c42f0862d0bb6177c32e81a3129e540c12380e304de117cb15827515ea2ad4874912d09c225641e583d3318e006c46e4959875e1e44443886b12b20a9c0bb902292b325640e9832a956b00bc0f48ab522de213427092f907a52bd688191f5005e13841e9888b100606f415481772095038e3d5862d31a61e9c2e286310bc2176c2ef865d0346253ca8181a704de117c53280e3093e14c4c6d824731b209d4208817702e225449338bbd11ba006c1e9888b10062bd488191f520960aa40de4af5956a42047e190e91eb244b48118057054e044cb514ab5837a07a4152916e92a3631c8ae81e923a9038e3d586310f4e17142f0862d0bb6177cc69861b0346253ca81826f08be1d343c880e3048e254427084e3225a47d483581f502ee3c824a8d2cb0a79091e2ef85e10f5644348e581e903ea455c13a8efc81c729942928a650b0612942b585a3116222d493688090d9e1a5c0718b350d3a584c61380b51569038e34b8a650ad6168c45a8829116249a42bc84f52b1e154404c934501c629444fa82470fc1253e32e81a713be1974532856b08be1d3424f852b0a62253cc6e8951160e1dd43b68af5161e638e1c998c98b0a621a4a8c4fb0262563cc4a8084929f253cc648950b1c315e427a85592dc6041424658df8af213d225bc4b73195637632e80771dfa3b0c7798f21254b00bc27082a52549636ec6d842731af44340fa91cab1a7177c31685e10c6217143d587a731ae634ac6dcefd1d863bcc20881e91e0e579476a58d78cba196c0d381a309962994c6b98d9a236483492598d5005e1384952d2a507a5635e24f84a51311635688d924b054a477ac69c62d0c62068cc6981a70995634e31885db0346069c5329247094a127c495516ba3de44a40f4916ab1a344a40fa91eeb19f1dd4957545f89c2517a13ac06111be177c2ed862d0c625ce413a8489034e1322a81c37b2a0563362709216b19715d49e085a8b19315e4a8258c7a232104488658c586fa1f52c61c57324e9630619f96e4a86756b434587c528655daebb58342b17f16141b8838f0b4622c445988bb24d249cc406954b0f920ed43a68705062e1ed2c5ec293065e525aa9ac3710cba54d4b7a58bb8cfa5df2bc6d77d19c219c4bc658b986fa5942c5bc3a90fd162d60d7911ab16718242015577871e55dac58c36d064e22f2c57c671289962b634187390fb562ae1cc951aaf230db4bc856cb84f65b2ab2ac1332ca95ff61c197fcae7303f4b9c4e4f8422393a678c39919e134be1b98d2e828f1e540a342fb8ad60beac54ca57314f149452a4b1987262c62c52cd2b11712c8e1c7838b07122c8ac51c5df086a0fb2b79c57f2de562861678ab70599627e1bb87c8a823056ca0855d582661cdcaea966eb13b22e44ee589b8c261e3ab37c33d2cdd6266009800d0165581eb0389caa0e304a483851379dba07ac89b58978bd20fbab0fc0bb2c3d6256009800d0155624e29a8a48b123185c2e153b389064ecac47d4410a3162360fc81eb22bd084e1098650b11715642a584f8b1130e043ed581bb036246ac43cce90b4562162c2954ab1070d5c1a682ceb10316141c79352ac030dfc11c9601047961fe75a8eed1ba2329cc3ec1f31b3d61ee1c78da0b0f315ac527587789361284521412d89a604b2c3ac4d302d138c60c28e30b0e719fcb9e5871a96e08ac244586f86e25baac36c5e70d2561aea5b8488a0e3135c838586993be14d44f45867948614d452d586593ea14d450058638c2e56bac30c15b2d79303e250849b181214cc607585fb06e1baac2ecedd03de44dac2dc5dd0bc20b3ac26d84d131d61662ef83ec97fb1d543b08bfcb0af0dbc4f45855871e392a56cc5690ace2952568cad90a5a14cc5684ad995a6149456c4c89991214b42998c78991332242928c82b0a70e04acd87dab0a315f424256a5852a5a92ae6c5bb2b99613e33b867d07dd5a961b182972d4906362c3880f03196136249899497ab2f5429a8bfc825b0a54096584b8bce535a838c29520e156fe2db95beb0930e341db5847a882099ac22c3211b39610e2b5856914b961061ab938eb07f352c27b82cb09e92f3e24d8bceb07b0b4c168837f039560ee26a87770a3960e62b5856714e958feb1f91d8ab6300e4ad858378bca0f9a9d9c5e5276560d61ab834d05a92abe01995b095532aa45575833825e0112c18c46715fd60be1b7837113d560b603195d3806a021297fc09b138d44961c695d2a1fb3d443f750db806a58b2776c2bb22493ade3e0829325fd3ace77690db1d6e07b40fc8eb2a1b73bb40fd81f11d653ade75b81f321b53bb687e8eed03d207d47594eeda28e07ac77650fda1fa43840f78ebab057) (q (ReplayFast.packedGroup 6 0x17843d587a7173a07d40d981d5237213848c741d5842e58320d9c9a709c23c8209fd17d09c245ca09ec10504ea038c2ef85db0c5a178431887ab0f4e331cbbe97fd0e221f4c2bb813d027e06cc2988a13064a07520d9ca11064a5d4a09fc13f16122bac24f8325230263540868288827f04fc2988b04827f04fc192853115d904fe1e38495098246fa09ec13d15f614c457e413d946e04f432f8b5317be06bc24f84c1223504f609e83c70a622f7a09ed1090a622d62082c0e30c6228c43d387ab0c6217842ed85df04ea04f409f832522061e443d387ab0b8a18c42f0862d0bb6177c13a813d027e041419281b30bbe1eac3d3879123ea517c8e54105864a16748fa91cb23de440c8c08b9d005e06bc1e88885110e235447787190b6619a422f849908ce63547bc8105099507560d790ff09c243e209fc13f16d65df4bfe871116c62b945af865f160d04fe6638a4e827b09d407185df0bb6178431885c50f561e9c4ef8bd1027a04fc5eb831f169104fe3d387ab0c6217842ed85df01c609d45e883710b8a1d34192813f239647d48f79103071e1c2c32d86552a8a35a4439888124d21fcc34d87de827f04f413a86070f4e1eac31885e10bb6177c0718bd10b8a0c948c091cb23ea47bc881870b0cb619546b4888126da1fcc111914d03aa04fc2808ba8844751fc95794491fce4754129941523e104fe0f586031de652348ea413d84ea1e9c3d586310bc218b42ed85df01c6277c5e8874d0eea1dbc09e83a3027e0a84192918123ea47bc7019103173a196c32e82a9184e304c581904b178615e424698e109ea00e4111822f050e154408a95b920050a863a687a70f56171431885e10bb6177c13a80e313be2f443ba876f027e0dc41c783252a8a472c8fa91ef220621cc385865b0caa49a46b487df11021a6c3f9413d8ede1dd413a87a70f5618c42f085db0bbe038c4ef8bd10e9a04f409fcb6d13622d9209ec6310ede1dd416c87a70f5617842ed85df01c609d45e883710f761d345f08ba915720c940c0838d0b160d0c8e591f523de440c43988750cb606cc150926d1ad20d2c0c781911102023409f813c97c326c452449df93be28c25ebd1cb23de440c32d865d005e56f24efd66f13be291c18f8b9c93bf2f5c32e89df143e2ebe149963897532ea43ba876f18592ea65d4876d175d2f5e5838a4693630e3c2c4957530dd09d6316863114961e9c3d585e10bbe09d44d8962b134d26c64d887ab0bc21e9c13a82d30c62177c5eb8411084e13840bb8f031d7e31cc0f48775255e3b425ebc5e10c5a09d4b378a709363253c3d387ab0bbe18c431689b118422e76b4491f4929f1eac31885df129d26c62f0966f04eb18b450a86310c5a09d4525497d8b0a606caa542758f4e1eac31885e10c5a176c2ef80e304ea25f44d887ab0bc2177c3188b8f0c0e2c4c31680e306360a945ce877506552e3e8e582a5221926c627d89b106362e743ba8b8f02ee269a5c7c4fb084e05dc63949b1978626c48e38be10822109c2bc96e323a23bc45de848c92fb1eac31885df064a253e3038b1323950cae2ef85e1221a631c213948d1d8509d63d387ab0c62178431685db0bbe038c4a782750c0e25f45c78bf30e2e0cac18d8b9d0eea149c5fd432b8822109c8e8945b06552e3e3d387ab0c5a176c2ef80e30c6217844a7827512fa181c1928b138822109c779945b23a925f64be8bf3064a472a4d8d1ed238e107c208842708ce47748e88ef1177a3dda4bec717238e149c192831b17f61dd45ce494f998e5df4bfe87d30aee253c5ff8bd70a622fca4a7ca4b129e0c945898b8e929f26c44a7897d162714c45c249b1a1fe43e42708a7092fb2c4c5c7494f835e253c589496d869a0d3ca1788f906150cae77484e11de109d63168a8281c7038c31687a70bb609d4c628a8284eb25b413a87a70f5618c431685db01c630340d198c5034e26d424f832a92db09d43d386310bc2176c0718c0d034663144b681a7136925b6298852b135626c4b37877512da0c6c4be4275834e09d2614c41123a240fc2708c28a0474574208915699033b642088eda98530aa45c442758c5a1e9c3d586310bb6038c60684a3034609d4195c4c923bd09d63d386310bc2176c071862d03463034251975f0f4e1eac31885e10bbe176cc6280e30c5a068c606807714ca0cac25181e9190230a4c6a82a509963c8413a916e99030de4167962b0526269cb4c8411255e3c1a614c7a70bb663140718a1886570cac77391b921ee46040bb8531054a13ec5c44c0db18a293a573c5870b464cbc692495988ce086457340e392b2038c2988c0c81c71e9c3d586310bc218b42ef80e312b22634614962b0e2e2d9a614c7a70f5618c42f0862d0bbe038c4ac898d2c562d9c0d38a650a4a30a48fa877506362eaa4c6c9a709c23c8489681f523e9256607185df0c5a178431887ab0f4e25640d1898c934f635c77e498d934e292c0d38a65131a01dc49b498d990231cc7618775099e13d42a385790a36132c4c692af20453206a179441190231cc76184cf09ea15e4265898d20473b2c0f48eea9903109c20e91bd03ea4412639cc731d8607a47794c73ad323bf447c84111e0d269e610874d034e29942958c730eea1db44d34c0d834e29925e1c5590a9613d24acc0e30c5a25645384b358b1e544a587c57325b2) (ReplayFast.packedGroup 6 0xe01387ab0c0e00bc00180651de626cc8ea841723be3ea48c040658c0e10b407a404b833e0342001c7ab00063bcc0d887ab005e000c77989b323aa009c3d391f5088606cc30387910c720194030804a80cb1e4479786030bfa45348f896911be2237a025d14d0c063cba001c02f0f56181c03290a70096000c7bc801d044601e406f80f484471eac03290a704464754283804b10224db41f940038f560194853822323aa141c025802f06960fe47f383f31122224c44b8825106a205c03c8003000a03040a283d304860b64a24914c87f31eac01783d3229a4fc48c043d383d6440c09e918086971eac01794b123be03748c08fe727e2453409e81eb2205088e3d5802f0c0e10d4111834b2962477c06e82d71fcd0d2e0398f792cd6037c93391de84471eac017807300ca429c21a93c724be117c02580270c0e088c8ef94b309e6499c7bc91ef1fce007404480791026206c04e821922063e7c8c042238c0e1e9c3d58027005e019421a8073278e497c248822307da380470183d308e60d2c27843d3805e009c21a87a70f5601cc03293c707da181c92f822309d615e47008e03065611fc1a5c51308050cae01386070916219c22b82758ece170a111c073278e0fb42bc9275080506ce26d84e507da01048254065805e1eac03291d5086a50ba032c7ab2882453401787ab0c0e019444b938881eb477c6bd918080cb207c0328fe7230235ec8ef80f504ea3de209ec22b1a9503d606e801d011207ac8818d4b085e085c8f7846501390196032881f032607ac8c091031af603d46a5842f23be085c11591ef1ef2119406f801d013a021c066402f8f5646043d591cb0f4e47d40178ef31aae222c40b8023027a06cc8ef8223214e012c03c80dd01be3f9c7bc93f1229a09d60f59103048f08aca4f42238f5606cc8e587a723ea00bc7798d5711024db409e822326561122111d42f23aa51049c4914c8367009c30386e50c721eac8e587a723ea00bc7798d57110e4bac09e8b9d004e1e4421c91d50a7a3bcc02786e51aae222c40b888725d6141c8539441229a07ac88181b31de6008ca4a80790b3a088ca4f81cb2cd6003c9f9422381ae08acb35819325e609bc0d541b38046117c2a080790b3a035c263402f827a1e9c3d58b9d239647d401386070f2246040178fa923bd00be0d9853d0ba6228c95883cb27761184231802f23de3de4024910283ab180c9c341b38a0252348ea8507036305c4853413d8f56472c303840d1625038e90684112451009e08285df0bc218c43d58607027a009c4d38427082231cc761877503d25a64783806f03c9009e09e80e304ea177c2f086310b8a1eac3d38607036219740d9921b221a2e3c0f4918f22ae4fc4b9c8d0328825a447f78f83243242d43ba8051004e52340de9203108e141c2fe936d07f106ce07182750362197432d813d020a177c2f086310b8a1eac3d38607083e1044c6c81b30eea5a444a88ab521d250bc0318bbd24ce51540ea8f591f86420402b912b00520b7c12285ff07a621440eb41b388221714a46832b254a48ea0d8c1050bbe176c2f087ab0c0e485c8b5841100c2079491a8775291904f64a7810481c7038c09e8bed027a04142f087ab036206cc1119181064a0c7c5778af92cde1dd458685271621088e0d981050bbe176c2f087ab0476088c123958d22e62ef42089174848f176c0d987a70bc21eac66181b1027a04142ef85c50f220c9418f8b4f0eea2e3487b91b9231e07d42708411054214ac77382471095088e8c7841f234906ce0d8813d020a09d407185df0bb618b42f085c50f561e9c3c881b3069612dc11184c10996128c24a85af136a41ec62545afb1962c3c4c68c44899746fc2138eea89830c9418f84c1161e26345c48baf178d088e2988222896f041c25b44c197262ebc5e444b7869604f408282750bbe17843d587a7096e05dcb9284fb17120c9427d89ab0946446c8ee82a9208112de3d585db0bbe09d4082813d069614c453298cb02ee12dc52e84952f9d12de09e8325063e13021a5c7a70f5618c42f085df020a04f425b898d02160d2c5ce81d5064a0c7c0f484c10066526c81144c1820a1eacb928b4f0eea149c5c644b78f4e1eac2f085df020a06c42e2879104461e9c3d58631020a04f4085834b0bbe1784c6384b70066526c4a89023082207a48e544b78bc2177cc63972509f62e241928c2923950d2e31889ae854300bc0de4247a5d623bc29d85af0a02523491d4223934e109c7618ef31e4200bc19285af270a06f20d9c289021a06cc5868531034a2c520d9cb0f162a127cc6a966f15dd06c613a813d020a038c2ef85db0c5a17843d587a7042e06cc11181b105120a8432f82190696091c24f84b703ea130408580fd1f21130678793631d0912de8ef93631ef10d2e25b8c45021a2c3a150c107021a2c2c24f8495048e12dc5878c44848f31f4c708c4a8363041413a85df0bb6178431885c50f561e9c3c881b1231245ec123841103d23b848ca913b319e52320d8c1b1035e197c10c84c105420d2c20f918e869746841a59184898356340fa8ed91dc60d2e1e987ff0b5d0a8615091731ec207a407f8031293644ca150c41107a6221c47785af232e2ef47b44223a1ee0a24886841f084e446c0858ec28367177c2f087a70366075688684e1225906ce07185df0c5a))))) (q (q (q (ReplayFast.packedGroup 6 0x446088805300c236ac0f888548d73106c35c485580a610342a6855b129e264ca5b933f2be91ae6088807b00ba017c030804700a62c1c5898db11ae21ae41218b110c060b7c0eb8855106a05dca478d468d7335c46d88d1906ba15540cc87c50f820d8c2ad8b150dba1ae4143860d06720c5472a85231be6142c1708aa712f12c566b88db11a320d742aa819906c6156c726817d0616146ca3e4b13822201ec030805d081a0d9c1ae85e128521b9413684c9034e0a1a583c11106ba01742aa805f03320184029836706c6156c1318b071ba2181c30283150a46375c6858d9f28fa357a583c7c50f86222c2e185e10822383a4c6c6df0c71044601a840d010a04242068035010a014c1b383550a9a156c0798d4b07624beca5b8d8319ae18f40888e23083638ea088c42b082e389a079c0f3083e104471140f39c0e105c7054053881a157c2a68053160e0444c168b0d01e6583c08580fd09164bec4c640f3881a2c1c088803500c660b41b3855f16262ef407992ef00322c548389480962b0d9c1aa81c7039a179c11e4b13881a014c5838111161a10ac6e64b0db05a2bf470792fb161a3742588c17d1be52c360858b0896172bf46e84b098abe1534217813d09152c1e218879995fa39623c9c7910f321e4c6f38a131c312c0e32186c50ccd187671e842f1b990a0670889a71b8d044657e8cbb0c3a014c65785ed15f2328c445860f198215542a687c50abe0da4be68cc90be210340218afd197610ac65b8281022232f446a864310b61bd4662933d155f07c465541119116183c66092fb08be352c10b85ed15fa32ec1b38355050251cc11e8cbd13564fe2029c42515fa10342138cbb00c643bc57e8427197610340318035305a2be40e68db100a6107c71d4053853e0d9c2af80f301fe346467692ef00a6006455781111a8e138c6794afd8bc203b257dc6dd0d6d2be63e287c331212bbe2b598be95db1b246eb4aeb8f861f0430a878495cb1f0c3e096de9573104c5bd4a138f861efc5094ab59c5e1e4c7194a1385825eba4efd57d17322d4418e8bd881db1f143e19780815f00ec11580ed015d269e37189a6936f1f142af83690aaa153470e97cd1c0d26d60219316803b00742e395ba9367119c1e749a78f8a1efc4d349ab8f8a1efc36186c5197a269e1169708932f265c657841d1c0d265e20884271965264e20d8dea931b10942158e0a92a31e5c3d18dfe929f106c2128e06922f05c46b848ef9bd6016c6d148979b5a016c71148918c1e375a445c7c50f8617b42e148518b9a138423083ca9097172c2e48e18908f52dc25794be90770df43eb48258026117240fc0612ba5206e25f84b501621b747b648178bd2630a409c33b02c5204624c865b05f51ffe3ff89b70cc6264a3ffc65f0cba265a3efc4e10ba61c723b1c5050c021d8a38cc7a7273919a615f87448cab1a746d04513894a02ec28945b3871a161c9a945af86ee197417d45138b0e15ac41d44cb874243f2082c63d020a181c31c44c1870215dcaa844b786425caa1fcc02b0baa06f21f9c2c12e950f4e27d84cf02da13d42a3951280cb01941e98f0681eb0d841ad830a81c7144c433402f805e038c02080370f560034303840d07e635ec07a8ee7083a46621f9c40d2c460d2e1a5841d085a48a21a5cf0f082e3c1a0d8d69903de06c2071c02f001a181c20680e3080e01e603c9229083e480a071c02f004e181c20686390dca003407a80e286570a8c152906a81c7038c8cc40f58c0e101a017c0270c0e103431c802f01ea0cac372834b084e463a1e9c42724050d2e01386070c721b94773432b86563bf420f8f0e865710b4213920c81eb103401383eb0c0e00bc07a832b085a0d2c1e9847723490f4e1a5802707da0fac2bc86070c72469436c846b2332009c30388670ece143428997428697181c0018d7b24521a9c0f791608657009c1f683eb0af2181c0018f070d4e3b547738d7b2c160cac09e81b183d23b0a07ac065082e10747878d7b1dcd0196208841d1df900be0138607005e019403c8fa901c710448c7407987e2105c0714065805e009c30380652406107c0718fa923310196303840d28b500be0138607081a18e43d383ed07d615e401781b100ca01e407a948d02ee49d203cc4b90af2009c303868104fa122c376823b08ae01e207ac0270c0e18e4032800329b20d2c0f4915d2332018407a422388ae122a032c02707d60fb4303863900062374a4d915d00ca53640f4834a80cb000c2bc86070d0207a41a591991aa635ec03241b1881a00bca58802707d6181c31c8003036203f4053822329b20d2c0f4913e869726cc88c41b191ba526c8ae81e9223204f48cc402f881a009c3038639000600bca5884170362446c09e91a4836352c40d8422380c25a4446f87691a3a06ce6d286ec80f332546a9907f0d8100be206802707d60fb430386390f561e9c20b8171005e035ca4d80791f52570436c846b1bbe05dc2bc942d24ea15442ad84d1275a51341af835906161fb43c740798af2469437081772a6500be01780271c8a391c3038639000606c488d890500f245820d8c1e922c24694030949b01eb09e446f4079804e0fac1f685790c0e18e400181e9234a446c3708d5300cb122c2ac8cd6805f009c1f580730c0e18e47d489170db212e4247962d04ce44fcb5d95ed236d) (q (ReplayFast.packedGroup 6 0x269c0f989931b460a046fd8be70d861b145ac8df88503014c2af854d0bd652e470d929b1a7212341408cde81e717dc02383f101a61134029855f0a9a0c5c0fd81f10f465ae46578ca3160e269c07985eb2972386c94d8c97091a323c140c4e308ce3022079ccaf062e0fc4226854d0ab613d466284e11e5e308c64d94410f69034e0238053006a03cc2f594b916224cfc0e587910a7a034c2e5884b1a7207c46998d35134e340c1158d491a9a3354590802921e1034e0298047006a03cca5c85eb16224cfc29e85f70f22072c6f3828103e2194c6d38dc701fe340c70a8b2111924db444194151ace344412880d2909703cc99f8e0300a6011c01a80f3297217ac5889113053e14f42e587910bee21fc95888cb0c4a1b0c440936d1106138c0e5855f0a9a05246c9859d1096376c4d3810b04561234263484b83e22e746e0453d8f22383c6a384e302e235c42838f2f0b564bb20a4c5051a3e5812079c04700a615342ad84f501e6383c7288149122e37cc3d085d30a0e4bb40bb8d46829313842e983f100a615543df855b02f6351c6bb8887105e4bac0ba851b1ae2141ca4e94210e1e31da079c0530bee212c0798e190292220c6bc817501e6014c2fb884b1c3205244418d791bf607c43d18dbb1bb251044d38d031cba2ebc732414980a6223c44a92b111a235dc6a8817b1bf607c43d18dbb1bb2269c6818e5d16423992079c0f3029214f444f80530bee220c44792b102f62ae244fc0530bee220c44a88d10ab60fc42aa81390a361e743e1835d0f820d8c185878f0c1a227c0f88df91b8a2c844d38df4913f369c2708f2e8a7b0524079879d109614f40b887639ab607c46b1453d8bee014c3e287c1132e05d45cc817b1a5a21fc95888cb0c4a2c8436192951ae9052607981490a7a13846b3817516d514f60798149008e1d8c44f853d132f05d46b3453d8a0a1e74029853d11462284958936d277600049e5489f82ea35f23b1c55507e2156c28c879d0a9a13d43da8b1518ea07c42828dbc8a7b014c29e41498aaa0fc42ad85190f3a17dc2a684f5008e014c28388831126227c0a484e10f5e31d20a4ce1d1b4e1bd4173876281e71e7442585f70ab6153427a8053029203cc4418893113e265c27084e51c3a34f437a876305b20b8cb488de70b6e2d3a4cbc0531e5d03ce2ad854d09ea212c0a4879d00a603cc0ba8d7d1ace1384282932d0ff503ce2aa83f10ab6153427a884b029214643ce804700a61ed407989a71a062f244cb889511a22c845e34b158aaa0fc42ad85191bfe2c546f340f381e6376a5e4c0470f6a15541f8855b0a321e742a684f5134e340c4cb8baf178f39a470a8b158a0a2c525d7c84b006a014c1aa836316421b14a0a86431196234c5d7816d05a207340e385b7042e08ac120866719a2119c6884baf86ba0d8c1878d0104a24c6a0a4c5f700a61854a2081491106357c68182411aea505468041498c2a5a4416c855b07e21554a20851b0e9a1e742fb849100a61efc3e0888f11262254958883525d623443128b9d00b22ebc14084e1277600140a44baf8f3a17dc3628f2f09c238545d4cd031b8d2e76a208b991abe1b146818d748293141c63c853718ee05242b58ae69733357c4d38d7297271b745ac4b8f8f861f0430a82f90f0d2e3644792b115712dae6d38b6583e2379a5afc22b09192d663e287c104a65b3a583cb0719792d4e0f98dc0957339cc7108ab91aa92d3e01f92fc932737d40fd8cbc931b39244d38dd081ef07cc6dd404781ee17840238993131a2c440794b498c160c32079c55b0a9a13d42aa83f10e9a14646e380f31bb12c562708c749327178402387c50f86376c30385c2808f17844d386e5132618dc3038b11008e265e2ad854d09ea15541f885191cba38440799258808f17845888047134e1b949b886370c0e265c2f88643162a386470e85cd27d21bd4a914b158bc21b9431b85f11ce62c4e6ab888126da362a588c7c30f7e52e494d8740932f014c70a8e5b1cd2008c2e793e9111e4ac49dd8d771cca52e46a6499381ee26362f087c50f8618ac2e1410d9c424f3c73940f781ee378c3728993098903de07b810c8223307434e8c16821b043406b810319b61784553835d06ce09a402987c50f860d544c6823d202600342e19313022126362f08aa700a61b7c4c69477022317c46eb8d9f1a160224122940e808f2c440848b11006a11144cb86df010a011c0884b11932e2c1e4d38ca6932f333401a844529b203fc042804702221b946f1411180a618f40828791098a13244c9859d1e9a376a07fc36706aa03fa079c4e10f2a141463a4053881a014c079811125f6265a553c605299d264e35c855f0a9a269c123848c822303cc029840d022252dc4cb46b98abe153424380490909044635c8111007e04cc6a946b9822210344c9863d10aa527c1158aa729621ae2553c0f300a6265a42ac55f0a9a21546a584870dbe12324c9c0f300a6253c1d88996929f15342ad8d0890ab0d9c2af83550a9a1a0424586e50479044608880f300a632ec20e8e26822303cc0298431083632ca079c053006a03cc6a983b10222253c71340ff81fe042c11e411180a603cc1d880351aa610444a78e0e81e7014c206811110aa03cc4bccb0925f5215608886b98d72105c6e646b980a6372a088c0530d7204447138b131b95) (ReplayFast.packedGroup 6 0x170a1e5c7c50f86384470a85e70503183c2e140d381ee124435c80d31c22265c6e340d38be603dc36480530b9603cc31288cb2562318443f8281119252e4069428180a617cc07b86c90b9603cc31288cb25622dec27083cb02ee0a02079c0f709221ae43e1879101e61e743cb8e5d1cde223c1e786132a9d14f62a6855b253652e427a40af808e03dc24886b91c92265c6e8404781ee014c3e287c3015e14f40238e0f1c9a183c2e185eb1ca22144443882f02e205dc0be8d711a8e37cc1539420808f011c70a8ba91b4e05f45b2404781ee018c24886b906ba15341b1855b08c2011c30b92af15f217ac27a8707252e3994270879d0816310c2fa95de8e0f011c57c85eb1bb2011c57c85eb0ab6153427a80f708c2124435c806309c2199657c85eb255e185c20585f50f3a518c62145f58aaa156ca1b8d14808f011c6db817d03e237e2023c0f708c21b2c2e38dc10bf207c43e187c50c1e170c2f580f700a6011c9b492b1119618940a3c79d1ce5011e029802d0bea4ac446586250f3a011c0a345f580a60f2c2708d5102f61d1229ec0af01ee014c3e287c319763304657860f0b8617ac662879d0a7a521c46592b110a114f665d85f90bea328c664806f252e4f5cb5c40af81ee014c32186c7015e32ec65785c70be611846538793191e318444088852562235444c88cb0cca521c3cc8c930a7a328c12895e48a7b07c43f98cab0e0e14f466247998d8e26ca3c9c0f7195e014c70d85eb0f323312334c171023902be710805301ee124435c87930bd619a405785f3113e232ca43817d028d227e02980f70f3211842e386c709221ae446992b127f2318410b8b1119e91e6644f88508cd31b1c34b8653092215342ad8dc70dd6376423086688f2702bc01a80f70d8e1a5c32984910d72072c3c9822b1b8e1bac2308c388f2700d40e582170b8e03dc00e80530f3226dc671879308ca212e59088cd16051e6601a81cb042e15542a687c50abe0da4be685f30b8e03dc02984611606235c46992f911963184a43879719f102be01a80f70d8e190c0298e0f0b9e11846e887990396386c10b80af19d91e662f58e5101ee383c23086c70d2e194c24886b90a9a156c27a84e10dce3102334c4f509c2310207bc01d01ee38da225cdeb0c1607bc6d540f78f32391c07b801d1c6e112c66640f781ee043600e8e3681ef03dc723810d1cda0afc4d3410d81ee391c0868e6d057f1f143e0860f15f5051e3ce87a31bf5043630d96b681ef391c07b82bf131a051c6668669256204340fd87459bce37ec43f94b91a7104367238147057e03dc4c68ccd0cd2014c08646698be61b142e38053119618940f981fb1b462be42f5879d1bf503de15f898d0be6051c36285c700a61d1446592b1142614f442580f7195e33144418b7b191e325c115866881ef14f4029810d01ed14f63e187bf0a79043695887050219284e65389a7909661f23a2c1470b8e014c312879114261e5c3ce8cc51cde07cc5c78dba857f26342f981470d8a171c00e80531c0e372c65989a7057e4ac446581f30c4a36ac3c88b8f14262ad215fc0531106339c11583f30e8a38bc15f8b7b1a81269e0fd8dea931b00742258e36913f4ac43ce88cb1641212e2aa855b2bdd051e00e81471c52269c6e545d3995a38b20a3cafd131a1f143e181470c1e170c2f38e60828f378c4d38e111cb617cc4d385d3197a008c02987c50f86264c0f98db30c2e4abc99097ff05b20be46b98e5d24b214240a345d38876042cc16444b88760424c1643cf8f8a1efcc3640afa55a220a00ec89f0f8a1f041e7801d0c0a1adc36d8de2803b38842e984631602007471085d308c2374a00ec3cf1c42174c2308463003a1ae402987c50f82265c2258e4919de36cc1158e1b015e07c43a285eb1a3637d415f8b8d122d112e12986110d810f3e736801d1c421ae41e7884b160e223c72486c91872007435c8e2107e20f3c4258053160e223c72486c9182e112c2318cef1ba62c4e1158b1181fa02c2447c7c50f7e5efa425c01d0d7238841e7884b1c42012400e86b9132e174c2318cda8ba7007435c83f100a6174a425c01d0d7238841e786e68ba7111c60343cf8f8a1f0c2f085c30bc2014c3e287c30f7e182c425868b160e36cc9c4888f1ba64ac470d8cef0052118c1e68c07079e18ac26d85d30e823972583c4610d8e30e2425c5e100a61f143e186c315721184231884b1603012467e4ab99872301c31485c29367119406d84aa932f1f143df85e7045a1a4a48bc05528b1239e3e08e4922024962464ce5d009233d244fc01d1c8d220e01489b2909733bc70d8dd28503118423180d39a92012466a404782f6354200ec0471cb2034c1f887c30aaa1f042ad801d0f221e743cb80f3198a39bc0f988e71b7503ce2f58b10803b17dc0698053003a32bc0f98da71b8e2e4c4d38e151c222c84464936d27d2220c70e94411acd007607985f7008e0fc4069844d0f861efc140801d0a7b17aca5c82c125361d2200ec01d134e378a00ecde30bee034c00e8e5d162632f200ec55b0a9a13d402380d307e211342fb801d0a7a03dc662453d80a6157c2a687bf09c2309429e865d0cb62c045af8c088a7b2f9c666401d97263334029853d1cca2c8446588c925624db400e941519ea35bc691453d8bee2f9c36186c516b239b2140d6b91956))) (q (ReplayFast.packedGroup 6 0x60b404294b719ae017ca89830b0ec606646158bad02822a82079c01d0762352c02180530aaa15342ad81490882570407f80f3010a52dc66b805f2a2630ac71b85071b010526086801d1116396430596a0821b00741d880e90582222c0298149195604346f98afd0c0e182c21f844b1bfe23bca5b84db0ff5052600e83b101d20b0444585f11a96010c02984412b8203fcc168085296e37ac02f84db1e5e358a086c01d076203a416085ed195605246f58af902190526074801d07620b0465585ed00a61f143e1804f029237fc9f487fb112a136c46894bf03e611dc6d1899327022c846fc414981d200741d882c10292222a1e7ce03028f1e8c72c40e9803a0ec46a5821701d217b45a7854d0ab613e4a5b8441087e52fc22f84771cb2014c0a38ccd0f8a1f0c1e78e5d0b8e07cc6dd9381109639921e7c33d1aaa139453940e9803a03a4a5b843f1cb200746a580e9297e11e41b3835508ee08f4a5b84b1086610fc220888b0bda1f143e185550ab60f3c6628cab19661e7c0f88ca32702185466087b50a3233244d58505190d0f3e0fd8e0282931854086c1f31b4503a600e83b106aa0d8ca4b40d3a97e2c246e640af829202bc00e888b021a034c30a852281a70fcc1e7801d0762052430d810d2616034c0578491111615542ad80e912f210bc21b92590a321e5c63240e98aaa156c4a880e90c2e146463245238a4610bc07445239b6607c46fa43f38a02148c1f9410d879e034c00e85ed0a9a156c99f810c8a47034c00e8521886e52021f9c0d307e6141c28281711af90fce719850902e235aa1e7c149003a17b40698521092252fc584888b079e18543e287c3270215542ad851915da352ca5b861b2c0617e21e7c491003a52fc58485ed01a652dc0a4861b1a960f3c57696031b3e07c46e28c59267e2d3c6ec84e51a690f3e00e85ed092252fc5848149079e148c69a8b4f01d10f3e00e85ed01a61484445860d092252fc584814907620a7c02983f3079d148e00e80d3092252fc584814909ca37641f9d33f01d10f3e6ec85c90f3a372c6cf8ddb00b60f2e37a93cb271a1c720a4c0d3015e00740a484431c9210bc6e8414981a603cc0578491003a222c1d88d4b00a64beca5b89790796372c09984db053e0d542aa83630ab60b4439b8dd10c0e18f428c868111ce37d46a4879b02910f2e00e94b725f6034c2f6855b267e14f207bc94f0c7903ce00e83c5086e2c32074cdc503e2367a069c0af003a222c6f1842f197a034c6fa899303de39243058db281a700742488b09079652fa057c0af01e6329c00e8d4b0ca60d9c1aa80af047a0f3c6e5801d1116034c30686111a96194c1b38355015e08f41e781710aaa156c291835d06c60c546cf8ddb1abe14141738bba81a700746a5865306ce0d54057823d01ee12442aa835d01a61bac0748269168203ec4cf8d0b0176585456440e9803a0ec402183630ab603a21e7c01d1a9610dcc1680a725f503a602e80e9011e4ca4981946b2b62047207bc01d1a96194c1b38355015e08f4079888b0086014c2aa835d0f820d8c303860b194e110c4ce94b7014e021486d805f276e066418a8c15183a2e94b248ab2815f03cc248801d111617b402987c50f8625e409e8b09015e110c3028c8f198211943638ab8815f00742488b09027a0f3c07b80ae879f00746a58273079e124458494bf12f2222c1ae83630796113c1f986152d364c6a1f9c491003a25e41e7844f161252fc1e583b106aa0d8c1f997ed0aaa0d743e083630ab605c418585d38a361e221f9c01d09222c24a5f83cb027a0ec498585d3187611941f945d392a239621e7c01d09222c24a5f897901e617b457c843719460f2c5578cba81e7194c248801d111617b46a58073079e03cc4bc813d161209f431494bf089e0f2c57c83f308ca037c4c843f399da33640f88cde81e7124400e888b01e62bf430786ea81e7007444580530aaa1f042ad80f30c0e18a431385191832305460e87531bb503ce00e849111160ec4375861101e50f3e03986530922007444583cf0ba62c2c2fa8665089e0fca332c5550ab6181c28c85f99b96376c2828c628beb1b1c6e886051bad174e0398491003a222c4bc8b09297e0f2c2e986c70bea113c30780d28beb18143058df903de36da2e9c01d09222c2409e80ae879f01cc32984910c360f3c1f9c01d0bda157c2a6855b25f652dc4bc848b2d720fcc29ecb4f28590f3e30d8073092200741d885ed089e2be41e7813d01e50f3e00e854d0abe01cc248861b0ca6122ca5f96ad079700742f680430a9a156c99d410d969e13e207bc6cb1cb103ce039836706d20d74c3f96b881a71b2c3638e4c815f33f42328c38803b04340578afd003a01cc07b849108a24b72057c10d15fa39645a9801c808f1b1c9fc401d803a011c57e8dcb008e007457e8cb329b2085c70385e101ee124435c80530f8a1f044cb8e1b1c52339c2e784611106221446a80af0d861b1c2e940af8f8a1f0c9fc96631c59011e08680f709221ae402380af01a632f44cb8ca681a7034c1e78dd301a60f3c0798cef01ee124435c8b1281e7034c1e583cf0f861f1472d860f0b8617ac72e84e101e614f42e580f709221ae43e0846318c24ac446594690f861f1430785c30bd6397403180530c4a17e43328db2879f03dc24886b90f8a1f0c2f389971122) (q (ReplayFast.packedGroup 6 0x3f60888b32806700746cd80fd021638dc0b68e59006635540bd8e210bae10446bb888126da108c6e0805b03aa4f2c28084e70baa39da211c0fd021638dc0b68e590066355400e8d9b02f638842eb84111aee22049b68601199a138c2ad854d09ee4f3421194511b022c5460f4601862e00746cd81eb27d2370473b8003171d05ee0858e3702da396407e85df05ba39dc30080331aaa00746cd87c50f8614143ef817b1126170c41a860b1b8207ac02d8ccd02ea360417393f48fbf05b472c85df0066042c71b80fd0a9a156c20e8417199a391c01b83ed1bc613e43d683ce8bab1f0c3e084fd8c0e1e12273c7ab0a0a39da211c5550ab64f3428d417b83aa0fdc6e08059279a36020b6c16d021638dc73b85050836156c2aa8519149105b607e801d1b3607b40fc8dc128a23332085c01d1b36042c72c81ed02d9042e0198d55021639dc07e801d1b360d542a687bf06c6156c30493ab1ce60b54154817b1c4213f42738b8901da176c73086f50baa1e543ef8b8711e618b44018b850cba0a820bdc7c50f86177c2e14103820602c2085c0fd062e1f0c3e08613285e36040bd8e5900062e3c08587851b82140402b842327be0b6407e801d1b3638842eb93ff02f23552211c17b1cb2184c3fb87c50f86018c2e18ccd0bbe109c710417b8c2605eca2d8ccc82f700740fc8d9a82db4b746e040fd803a366c70180fd03ea333207ec0fd1bc5042e3e187c12d4d03f607e810b1c0600746cd83670abe0d542a6836300665abc0f48d55059a3704151973900c2357467e8f571cc208fc24689591c4104062db878481fb0074b5780fd1c0600746cd810103d23702080d7391aba2bfa07ece4701fa107c71040fd9c8e04042af854d006e267420b8e3711ba582c07e848a820310ac72c4033803a366c0808e032d5e07d40f48ccd1b82378c030803329363574b9c816d02162bfc710841f1c8d040600e8d9b0f8a1f0c2aa854d0ab6378c0bd8ccd03f207ac72c8dc127e24f343058d5d1a5236042e193ab0bbe39cc71081010dca13d45d484e1084e39dc28e8509183d04067108e610abe1534723848501ba108c230898902023884730801d1b360d9c2af83550a9a33f411f848d043260c257fce611c8e00746cd83670abe0d542a6848b19fa08fc232821915fd2f7e452926f28192f5e252935297930e7cb884bc786be0d441664baf8086352c83f8fb8975318f43038b9d804e18e25ccc0891b292e4e2f395c8971b0db42d94b7b865e44425b5c38f2de92d961d18153065e50e25afc7532a952d66104827104d1212e936926924c6212caa54b158a1639da589c5910fcd2c461d287ec95fb0e6c57e4b0d865a4c22585c5851b1d2c262528655872e19524c9c39f13252c1e7ef97dd236d2c0e25e945c960316144134afd865a50e257dc56b313d2bb6b4181eb03f245a255cc1fb03ee3b0a4dbc1e903ee3f222d0c5a1136e07a4b6c4ab58c661eda557c39f0fd1105620a922895433c3c0f59160934f0d9c4d34a13a26e446a4dbd13103da45e24d5cefd13563c1a4d9c38d2de926ae2098f18934f007411c4997ab1656224c9c37d07851d161378744931b0dc470249798ad625e2448c337112123261d488c892f30dc42d9495187160eda4a7c3ab2b0123be9368e168beb0cb42fa48eb803a3ef2473c3a31bd9238639b8df690fb0e0c33f87d4868b0e0ca8742af855e244c1a2887c91af0c9c1a148cd8af6232e33f956a91931ac4134489f8cfe36a244cd2772b69225e0e582d2912b15f4b59489185260e94b73488f8e1a222e1b89538910715ec27b48558c661bc2428c6dd0169212e09c874d0a3d20ee05d839501c920be1928342904f126c2d148138aee1fee2c885a88fe709bc95047998b1e14623c9c7490f711d8e2c7851a821304242644745873a4dda383c8e1104e030235cd193084a460a347c5770ccb163c2d4461d883a10c421391fa8bf316542b145f586f25b6a29ec32f30c1144e1ca85128a4709cc83f444b86f2204a1f9c03129510f3e22286e50c790f2e2db85bd0d1d05b630585df26ae4c4a0a4c08901b236520a3c4cf2a3a544a091c73d317904361bb865d0ad61f2a07bc4f72a5213e2079d19b03ee45da074c4430bbe50a2069c577107502be30993b480a7010c00e95fb2b65007600e80af01d2014c26d80d280a703a4057810d1bde0074445805301e638ec57e86070c1603da079c0e9015e04346f7801d1116014c0798e3f0c1e184430680f79c46225cb028e4281e702bc0748dcd015e03a407b94b91a8603cc00e83b1053e014c2178e3d1642048c46540f781d202bc079801d11160ec414f80531c82172407b8e3f028e2c8430e4147815e03a4029801d11160ec414f80f31c8217241aa810d06c60b4430d85f1119623ac38e86f51c86184c7118f2f1ada37340b6844f12f1043605780e9003a0ec42f6854d0ab60b045a784f901a503de30786110c1a388c44b83cb1c8503ce05780e9003a222c1d880f71bde0b04720879d0f2a03ca07bc79b0f4603ce72186071c7503a600e83b10bda1f0c3df80e929720b0407987910e82043497d9473079e215407b410d803a03a41d882c11c06007421f814701e503fe3b8851881e703fc07996ab021903fe079810d003a0ec407482c11a96010c029855506ba15341b1855b0882570407f90db103e) (ReplayFast.packedGroup 6 0x1e84a7f988495af168c2c2858715ba14cc56b4e698d021fca733c38b26a539962b48b009cc70dbcc404e619dce07bc89f4e5d8a1214148504e5b87621cdca5b4e59841e4bba72ac03f1aa53946104826c9c9b0d5c9454ce390f621c44399269071e16142b58ce31a7139161d482712525390e0b9851e9c0b196c7024e41a14214148524e3f8c0e3ea401383ce9c7b1bd43ca94ae9c77178c32385c29c6f4f9c3eb4e33869e1f443814e2f80864cf2716c6532c6d38a667385592e39388e28291989c4315a470ec36d310138662c7840a9c2b0e345ac4e0f9d7a383c8b181eb1e21383e0fc81ed1d9d265e1c08746885356244cb924508523c3a0d8c1b1229a440c0f58ef29c1707a48b44e07a3d245340f691029c0b15c45ac4e039d0a086478d4aed95da5a0c87481f3224538062c78d129bff161c6fc4dcb8ae6372a6fdc58718e937e625285ae9bef0dfc75b4df59a9600fc27d4df3a55e623a6f8c37d0b5937be2be87da9bdb1bbc32286f09bd706fcaa148eb80c200d42f588ea85fb0c0c17e836a8fe3044c02887f09bcf0a64ab64b4f8bda2d3a6f2c43305ad23b646a88ec81e30174078848e9bc71da414d830e9bb716a40bc934a9bb315ec397977d0cee19ac3eb87af069e189c9c785c29baf009cbab446f812211bc99a4dd38f6600bc3dc4dd184e64a226e6c5dd0bb61f4a6e5c4bb0b51371e1d8848881e703cc88d47078742082413181d90f7e0e0c3839541030e5dd2383c3830f7e0e841048ddf261e1c1a0bac51f02ea11326dcc5951b7137161b694ca9b831cdcb728c86996f1d2c19b876f0d521ab4ba787b2971332dc3978b889b7b0e841af829b192d0bae1b682ea855b0db41564d8b8662362a673c57919cd2b963e18ae48d1b1b5c3464b5f8b0a2d7a6ddc1852d0d36e60ad97aa9b6f0074b574905803a24126d9c01d1f81355613e8d548ccb15cc3324cc98af633220afc59702bd36b61bd96be8fdf0ea43f74b0d87362c3248bc5732a09048e1c081228833106448b4dab8afa62b2150c5d705411c662ee871887f30aa41fc4da9803a41ba6d3c5e12ecd269e1aa89a69b4719d47334d9f8876515a64fc01d193d364600e8d909b370e846f242eb86320baa156c389055936561d497169b170e84b834d858f82596a1b0c3612d4935f611698709af7176cc124d7986ee36e26bbc3312ce50bce00e82f29aeb00747764d73867a5fb26b6c3372f2d35ae2ca932718ca30a26b4c59518521faa6b3c29b0e05358ebb288729abf0e7cac04d5d853205349cd4d5b87061a24a854d55814e59826a8c7bf2f8d35361d4836a9a333464ada489f8706227a486c585121935261b68bd69a8f05e427b4d4389b253b26a0d8050b4134f605d8cc29a7315ac5ac4d379d9207b47804d35866e5d8a27fc33709fd34ceab385a89a5b08fc37182369a530e34a9a4d238d821b9a68fc5911a25346e2c8957e9a3321cc93692691a01328e0f68ca29a2f0c6468ac3711cc61f22688c56b11330dc419388991155342e89f919f230134262b596809a0357ccb91956299fb15f4bc74cf9a4e655c267ac191016e043a679c5850fc533be2b58e4a983f21ccb7a42e399de0b8c60f909285c70b9c171913099df45fc171909a8cbb0ddc32e849f05f533b634b8b0699cf12c49644ce38fc61b1c2d14cdf843243da66dd0eb1dae07ac8984cd986320d0a66ac4bb28b92b861228ae099a315cc2d44ccd895e16a204bc097291113fe0ad84fe99931cbc93a4cc58b2a5ed244fc273113d330e892834299830d341854cb78ed61d94ace977c99670c641764caf8cd632bc3f685470aa64acc1a88650995f0d341ac92b3195b152c32847ef8d621fba655c73d20e9329e304943492af262c4a9c4a1093e267a4a5c09b13d91ffe3ff894b12a6196c4ab4c9b898e132421f848c992f09a4ae482629927126c5294c8fab7209a2056c013001a02b2643c8e125f659ba437c29310dd31f609998c298f30a4c19782d098ef1eec2b787f898eb0e34af5961e98e74024283903498cb0844c574c638ad20e343318b58985b177495e4c2b97e61faa0afc4d702be1472614c77d0eee170a5c9c5872c3d2d661b895568e0f08245ac827104c64a245c982368d471c1c351480b9016039a5d5c3d51755309e2ca87e689e715dc2c785a92efa1cbcc6195052a2601042794c258b2215dc3f58bf30fd9308630386ff0b850b8e17182df2279307e84d82e121051a3607486050bb63ea43464c13810234da346c6450c0a1adc9e983a92022176c3468c13182a1c8480f4c158fae151c64a87ea8d1b1a2c3468233192a1fac2a39748982708c41be8288981b58443d593fc98131064253937b28b1301e2de8331052616fc2db8de497ff0e0cbe497fd25662fee33985c297e718349a692b297db1dbc68b4be780d21012140c64505012f869b284ef0e912e3e31987ae9713167cbbe834f069a4ccc3f486ad2b392c563b7931e95ff0dc4c244ae586c61efc1aa801d059a1d224c4c58f28d925662c784cf01fd23ce20385bd08b9220637093a0900716543b687e68fef09e413347df80c65182300c03707d1174e9478d2489cf15543e0855b15ca174a211c7c30a9a1efc2ad87430d2a17a427b43b3ac5a022a0eac60b2d2105ee027841d1e9905b69b783b282235f2c43a410b803a367c6c281eb194d)))) (q (q (ReplayFast.packedGroup 6 0x161c1dc853315852b4e9dd8ad296bb58243f64b5b87be01125abcb5716b6300438b8bf496af2fdc5ae870d16ad19be1d5866f0cf635a2a87c6a90ca1542e24c85b2aa0b267c34e895ca9ff266429989a0a9db25ec2998976a9d3504496e84fea9ab0e3c458963311753e0e1988f82935b26ec29989aca1eb152487a496b93721c5c4b554cf8ca2170aa65c29306291a1e34386750b8552be9da844ca8af515c00c448daa2e1232a54c783293f1dec2e1549d9aa6525e1d8844ca67f4cfc75b52f5a5ea4692a4ac731250930e6252849b187103f635e80fd24910b0e3d782c30f6d0ad600e82b4a9274bbcac8845b04e92c661cb8b18a91f128460e54898c5618c42e15487893630fa75ec3a71d7951f626a851ca8d30ec488984f493571d9c5fd461d8c3a26aaa31d66b13be1284a30cf0f1ffa03647c8545fab52368aa2ec4cf2e9e09d4a2cc3e131bd515e9c59484a8a31a7461c54498b0a39942d184a518712f3e2508bcea5274b74a689292a86f03f4c3d470389aa1c0aa14cc470a6631525bdc15b16f53c0e7818912a71f05649c754158e2e6152a07cbeb281b14cc5f153ff8d0a1d1a6e8c67f1ba14fe614c8d50a7d311742e085bd0f0d4f9e1b89880a79f0d5cab653cd89362f6a55ec5670ad22af25e4d52728922f2257ec15b15f94f2e267857919ad4eee38b870d15354e8635888fca71f053c00c538d87fa11229c4c27b07230e6c1c853879ea232629c2cc950d5a2aba9c0cb93017621029bbc1db29414dbe1c1859ea6d70e0c33f8e8510f9060e0c1828f02d9226ebfe8c9490c357646738e29312a3bb23fec3832ca11e96942889f070619f46e8803b2616444a3b5cda30b8506e664a98b6836f06dc0dc87fc8a87187ca8a97870f4911a6bfe8bff2f92407c3b598b6801720d400543478eca407a10fc36f094a15a404d865f068e34c42a1846911362034430821e868f0dbc45988bb10ba203410fc21f068e5bd210fc09b0cbe087a9b4c56914ad2fee3428bfaa6c718543c7535bac6a5f629abd3e30dfe5c52413cb9324da22c42c38569104d438e2f490e2a69b017c0b441058f66374c08287b8a69702b499452ab87c613ea697c0991a5d2cf619f8162917315ac2d192ab1171216eb4a936a891b0ec42464207840e216a562cb3d15894cfe0fd972e9f9b3f9c7e681f1200122460a98890a677295c04d89e4901f161c4078b928cc309648d246578b1a0e34702857106e22d6472583b70cc2195c43992692a96558c996c5fb0dea22fa987c7c3261d4c7e46a885aa62f12ec3fd52cb84f64b2a93bc37b24ed4c4e13d96da9af308046bc530b874e0614340837f041209cc6da8523283a269c0548da52c3a323a97ec575095e1fea97cc4470c264cc2979c6812bb14b7e2b48e62a00758ec80197b705392eee1ba881091db1ac43a58bba8e3b4fe4476871c9ed33da43e4465986ee0e642b585a31b4222c4459926924e63494c4f87cb0dea17ec2e68659117d37ee1b88dfaa5971a049ad4afb8e0a2bea964d2692cf14ab61a894d489b3004426c52a5867a589a950c38f24ca363a671cce311494a560e082cea52308241d486b104e63264949970f0dfe1854aa78dd0a51f21cc48383b50f42342246dc70528590b961cc87bd030249b493482e510d9071e0e394ef1be91c2e2c6839906da0edc43992690fc61f842fd8cef1a72338c385871511b54a2e671986ea51309bc19c9702a4ef09ecbca527587b2565a937c3dd2b2d45ee309917aa4af13542e1521985b24b7c17151f58b2a0d341a987ed2b5235a28f7c595099e15ec3df87d325661ce41a683531ad2569c3f651ed870621a41f398370bd21f528eec5e907cd4746398838118f146e63d987b70dda1c848d9c6272b39467e382962ea32f18bc37851958af64d643e9517b88164cac0348c8ca2df0a6caee516bad8e331c398833d2b3a1dc43d951699bb219dc33582758ee209d289dc4d52b4132be3548caea26f133c2cc851c8fdf1e043f7513182aa3312895c7950f914496284920082cb165c0b28198a233083410594eca2235ca4c42510d8c661edcbe8935aa20b0f5463d50fd985235a461383a90c1e1aea87cc5e30e8d43ce6468ee900d20254adc80ce855f0dc42b582af1a1143c63df84cf0e5e5e2c9a350ef8d5a200a875c3ab26c1429619f8ab4a143115c2e1509bb12a101283fc58f276d31f63828c7ca0f74b5400c83e309ed41d639e9284a0df1bb4835c7211b4940fe01e86bea06b14246925023880610142db800d07d540461f58916961f15cc2d485510e5e5df458794e909f13fbe30982d69f830fa41f3800d21dd30961d48c249f7b0f74ad14fb982ce1e04bf24f8385265a126c4c293065e36227bbc32125013da638287cb0ca65432383c2710e0d3d361b895b4999b15d46664f2f8f02147a781c80d15fd3bc6041817e9ddb116496a4eeb874a3092774c5972a252d065a080bb15911f7e30987de9dab5b84a494ec98e56170a75ed5b9033105b61c787bd04020dbc0b64eb7a3d23c640f791689897607c6254e85841209ccba64e77841209cca9288c9193203ac3b587652a9e08f2739c5790e5e2f0c27a96e309a2322e33885c298f718cc258845091c71b3c47195629723620cb5e4b8397062e4463d8717191539be36f92909cdb11dcc1b4add871e0dc42b583b50f36) (q (ReplayFast.packedGroup 6 0x133c09988e1067a055498e8ee90fbe05fa555c38f07122aaa486c4a512193c0e54383211459235e58c859d035600bc46b8f83181f22ec4068cf714452f4e2b38a60979f15f4c294b638e1a392a46bc8d716332984580c53314d1235e01788d73072525456c48d78b3a06ac5b1802f1602294ca4a88d7094a253c5358a6d14ce4c2c4fc88a5067a6154439870524d2444246bc5a30b0a235a580cb0111af253c53647fd8ffa14c429a8a728ffb291c2998a4c8a872a1c29a8a4e805f24bc51a802f0a86129424d8a69141e299c52988d710ea49ccab887fd14d5150e2ce8543035521de80f8d6a900f15a45104543805e29a45078bcf14d614cc530857b099e0e0c1938b1914ce0d0c43c8877263a2024403874d0a852f3e2b588ab0e1e244c68b880d14465e4c2998a6d1f722982017c02f179e124424d8bd3141e2724529836d10d229ac2b58f031ed235845304bd3893612942488a0f14ce294c4a78a6d17a629844349839282a29aa5e9c6810b2e0614267950d07aa15e4a2f95932e9d2f3e2ce81ab141e165c0c28bd30aca15ac2b4856714d6294c5e78a6097a7253c70e8a6c979f0e0c8784b69934214d44c5402f805e24ba3f7c5950fdd2d8e5308b258a6229121dcc3b90b451e9626785950eda33143d28c26805f167401781aa963702ec59449a98a3a1e9628c815928a900be35d802e8cc31d1cbf2402f805e133c3308597030a00cc58c87a502aa320c98e8ee921d65b849b0874d0c2653c41d3978313522f3a3d2c661005e2c642678597030a253cad58c83263a4d843a683a70f4a2f3a58cc57b068926a62bc98df0ac6120423594608f4b15e4a2f87478ee25172017c6bb0e8e00bc5e947478e8e19844d48383074e1e9444f8dd12a224d824d4c59d0e8e26a443484c2935319840178747135205541c1867f16325b84641977b0a9215643ed86bf30a2303a58ccc0f250a15f4bbc959130a240fc24549a9a1d63fbc6414747805e2f4c01786610b3a1d1c261925716c62da426192570d0205548758bf719065edcbbd850d016a1b7459280a308f200649be80648e8f19843a389a9074e09cc9b08c830192031c94984d72b6200624d4c02f2aea49ea3a3c155307219844d483a704e64d84949851f0e9a1d1c4be8a508e8f09cc10487472cb126a6017815530722da458d87478f022fda017c02f0d771284522402f8b3a26a42618869307219842ce89a90986253c0aa92570d7628c4520802f0b0a168c45892691ada2c646d087e10d2e1d346d1931d0a3e1ebc26a92dd2b4e018c20097ff15d91aee4a786bb005e1d1a92bc1550d02165c1d3827326c2320c99b8b2501523af2017c62d0c4e00bc36c931d1b46495a3a3c5310e8d47b6203981102fd2c96b23823a935319844a7859713524dac8f68869068a21f456c854902aa4c7428d874d0f4e53c42148b24935350dc4a786bb0a6260e453b93e718b91d1e53b8aef18b919862ce84c912a626a40aa86612fca3ba426794f10c26320c875954526c216ec1d38f0f0c6a03f421892448cc326a45e989a90cc21d1c4348c0e9fdf0e0c2a484d50fae4ffc9594c8382aa165c98e8fef0a351d1e4d486610e8e43aa4b5c9df06851d1e1c181550b2e06145fb87770efa1e0416b8bfb0a36152426b87db0f1a1d1c2f58d4d272a60441a0965e8cc3254c2ce98390cc2320c35dd83912d5198626481550b2e43ac1d5935d0fd61df405a95570b2e146c2a486610d764f54bbd932f0b720fb4930532faef62c6c1f480789353254c2ce84c9265e133c4a78155263a3ba43b889a905ae590c07e532fa65e50de5188531146d4cbe997894f12a621a4a1b81550b2e061410483a726c23544a2495892822602428d5449a5ba13fc16b85bf0ee2057c14e543795b25634a1b8a50a65f4cbc4a9c953094a305a997c59d0992562c0aa932f0b2e512428f97d70a361dc434385490ab2135c242848b01523af435f80fd1ba605f41a554498b3a13240aa85972b4e00540068ebd2a654cbec1c859d0992165cac581552b1e0e9c9b080c92b4e562428d874d09ae3af4ad88a510b0a5124997954aab630d2c01b8078ab4f101c42785bf0b6e1dc4ad1c7490f5d563e61c983901fa56362988a111c3a29daac5c76d21d6445ca6895898326147aabed1a51fbe0374773527b942e14d45054b69b07249ec5b1d57516c614cc5b4557586da60e4c32838b076e21d493995750a623584527557594ea22ac539551180764e42607cad9181e49ec4b5ca511c3a282a4b4c96912d549ee2508c829637277c93d8b1b076a21d49398a4f2d0254446118d6116d133a633f977c9897126c4074bcfb086312c5e78a410b0a33a2625d8432aea1614aa5891b123a21c44068c4b0b4555d65028a1b145e559e0e982ea99d3168c58c8ce89897167424d8c4b114a2cc2aabc0b529a243aa4d4c02f248a1094218920d0fbe3c3a4b5c96b135155460a78159271e4e2cbdd4c8397a614d42988b871c3a320aaa2d0eb2dc21e1aa9cc1872ded54ce14391a4964b29442c28b25310d515ea2b80a30031548e4cf8499132154761b68e669a9b1f041048d4caa2f0e34bc853bb928a4a044a3536782e61eda4b1c325063e258a7fdc7770f823fec14e963b18513fee2db85bb0b720a749b34f8f9f1e3c3406c8ffa97ef147c88b94d119192b0e32597b88773) (ReplayFast.packedGroup 6 0x4bba4d5cb9315962a5cab88acc8f9f280c45589ee81fb135407e471fa72e146a23ec49b16dd11be1fe807083cf4b74a788310831b15242a390f529e2146a0b0c1611bcd03f63bd8d6681e700bc1bd97eb005e0dec0c680f3229a0f0c1ac80fd2cee5e8a07ec02f01e621a40c6837b229a0f0c1ac859d1abe30e426386bd2b4e079c3b8862b0c1203f20f3d7fd17fe152c4d587210f9e533a079c18d005e1674079914d03ce11bc316863306f60f0c1ac86df0db2130ca81823d24be5b1cbb9446f805e06341bd914d2f2a03cc0f381df0c660f0c1ac835708de5f4c3d39503047a5dcc168817702d6531c2508d0b174911be07981e70c6645343d99533005e06341bd914d033a0344bca80f303ce077c313863307860d5c793846f2d8e41c438f954f2a0652e40bf815928ae61dca63446fa8923c9a0f3c02f06f606348a683c3070e0d640ce80f32f2a357c3db97d30ee208f4068846f259602b40f398430f6e5f4c37486970de2124423e466f81762d1223ecda115463f32237c02f0b3a06341bd914d033a03cc3db87b92fa6540c2f586f10dd20f0c1ac823d08de1a5c248803b070e0d741ad97951abe130ca3980a308f64e3c9f6847d099e13dc0bb866e95472b3c05d8b468cdf1874c3c8da1183911f63db97d30dd21a5c37884913072077c6d08b47101e342c5514165802e0044bdb816481e700bc1bd818d2f2a357c2ce914d07860d5c35e80f31ae654140ef847d0c5656ac61c84c7163a531a23ec7b922721684040911281e700bc0c6837b229a06740688d5f0d7a0f0c1ae835b06b20d5cbca950503be03cc6d1866f0c62522413a96c70e065624ba68ccf298e11f4b3a466fa67e1682079c59d1872131c2bf94c702e205dc040807d2ada006407986312b1209d4a49845b0ca2012433740f38f6e03cca2e8f83267d54164a9859d099206348d254c7b0ba45daa2ecc9b0f71453619f802e999f129453342258f861a1c4d3418d805e357c1bd859d04f6562c0c686bd0782569c112862b17fe333c4d5c7d513561eca667c54b0e421f3c7159488844b09ec6af86bd2b4e21a426380d12ffa1efc5ce86390f6616f430487310a3e4534ab58233077e05c469a814f298e333c112514d8a92151c07f4c9b888e382c2274b1d933a05c40bb8147087a326a0c6c18d005e09ec6af86bd0b3a2c746d1914d28ba132431595aaa8bb00bc6af827b0d7a2c746d1914d031a1d1c1e087b30e465d3ca44860912a603f6b6280fc963b610c58e533f8f6e51743dc4c9b973a54420c6d839005e09ec6af86bd2b160dec2ce8b1d1b46453430d933f0922132421c94892fae1d9c2a385530b02147c2d18139116a063440486d10ca6326c11580a92aa14cfe017827b1abe1af46d1914d078234d40ef933f29121d9cb639589036208b41158dc6a67f254c6be866ea29b0f0469a87b70f72077c13a90e98bd6381a58ec02f1abe09ecac580d10d7a16742638c392aea49247fe85a3168254141e088b527fe34d48ef880903be56cc8b0861b03de1b44787865b02e2585c58e505da1d21384271817720b943a6904817709ca413a5cec7711739382e01b98969c0f381c70581f103ee43a275bceb7267e3bcc0f9914ca2bf446c8a2d14503ee07a48af5145a3ae07b48a255b3a3be45840f89244ab575c146d1974e8cdf19bc88d516d8d8a45b2705ce0b2245569ebfe87b727621dc413a8bfb17fe08346565593a94a146207ec34b01f9563e3e5951986ea28523f9c26f04120deca8c87f2ab1b0344ac5c19d005d562621e96c4831b2d040c68ac8aaeb16142c389d4a94f16dca5355578b7616fc31c5447a88e147aaa2c1f5223554ce0b89511935e147aa82cb45101e2b320bac3fb02ea1eda676c39719d9530e3778ded0d8133b66768da08f274ec43c9545d8bd609d22f3c2750f6d08de11e85e7046d51260d89773227150de9b29758a82b156cbd4836aa7ff02ec34e8ace9677129424d8b3aa7ab32bc61485c30d5a309a9cac0bb15954cde1ba8a3e9f735d3c7dc441588523c3c90686350c121052997c4990ca900be0178a349957165c0aa8ebc963715ec6554aad96362ab2949c447006e113a942c5952afd497e3408da30dd2189c2e152578dde1bb4313954e9c1b1524706511182665c7a7f7c0813065256e1c4838b12b53e0e22d93ec92e75b7428f497192e2124c4b948d78c26181c227402f805e24ba337d1df03d245820e0d505134900be017859d11ae19bc0e04e479852309a669c4cf0a3201b49db466f8af2133c7f781aa838316740d5802f11ae391c267837f030a165c0e082091b6a09cc1d3941d1b4a09a413296012a9e185430b85188383235c7238f83005e133c0998155263a3ba4af281c10cde4444149832f19a54446309837f0f0e5e0c2e0829705aa13ec36081bf24be10cc377822d0dcd19be98e86130b3a130cc3b8c83080e53c405694608383133c98e81551dd2184c838837f21d619bc3bb977b00d24e549c590f30382543c2e14e4791ae391c2ce81ab005e15e42678fef830a165ca2f84cf0266055498e92cf285a02bc7744e478b3a235c7f781ab005e167461c83a7098e391cb0e8597030a133c0aa931d26c23ba475e80c91906184c0df8081298643c6550911a9fdf167461c84c72a653e0e2ce8f8303553ee63b687af0c661e927c1c8d7005e))) (q (ReplayFast.packedGroup 6 0x2602551caa3134908fe67f8e7683bf08fc0ef4957973a18f24a9c95312ad0b1661c9522856b0b1415a514d8b7a4e12893c131255539be2ed8e6e9ff70db499b4aab871a2aaa6e8c3831ba13ee6b3b936a9cd300bc5314e618ed245ba616c7a71859301e1d08c0697c317a45f04e2d871a5882425c5851095323e1d38c8e9bd761cc5064de7870619fc3ed4a9587160e3c1c68a949b430eeca7c4d7b86e22972676d4871349314e629880299430e04acd87d698a743bc3548fb8979315a44fb4ba587162e925dec65b1a712e963318d38969b0e2cb7a4b398caa29b259bc9f119b227ba58fd89d147d2b8e8b4977c90ab12f442a49af8ad64f9a4d5c69d17d123962b498c88fe709fc79347cf9322198c4a647459c5a5c4a308d6c70e6a170a109c45b04251236c17933715c511ee3a698c887a70dec13d97a706b25e8a017c02f125d0ee6730918085ef34d40ef423fabca512c17b851e847307e487b4225a92e2bb2079c569265d00be01780f3047208fc1dc8e69044a0674075806907a50ee611f802f047209bc0798ddf2b160ee49428dad073a09bc104837b26921d14357932107224abc28f84e727ee5b7211fc02f047203cc11f82252b164a241e98069300603ac3f943d39b5a05cc1bd826f07224a241ce82090a3e139c9bc83d2844b36b41ce826f04120dec9a487450c224c84112928907225bf4957851f002a0f4e3c696c106d50ee6c01934b25121fca11fc02f047209bc2ce84c71b5a05f411f958b30064e44bd0423f847200bc2ce84c704de55f211cc02f033a034411c83d3005e08fc1dc837b010201f40be817102ee515c9e783c287a70ee411f823901e600bc23d83d30d022e941bd839110d205f40b8817707865b6ca81851f06ae0d64472823d0dd211e46d3814730250f4e0178239047e0ee423d868106f60e4498d80f3033a01cc97a86f10dda026405480a3135e18144d5938f0c7650042ee8d7b02fa05dc1e98b3688f70ee4017837b047e0e4498d859d01e618f4264895302fa56ca1dcd58b01a208e41dc8681047e03cc01796752afa11ec23c84b10ffa133c6a384f731be52e4a8143cf83c2549c30586e88773562c068958b047e08e443480f3005e0dec2ce96752afa02a4051849107224e3c26481df08de515c83887cf02565c7a11fcb1f005e09ec11c886901e608fcac580d1010201f4667945720e2053c1e0817709ae01ccb8f8de730720ee434a931b116a20a40738099166e10ec1e7851b1c0e151c2a9848c966f417c8ef96172496237e15384e5169908fe58f802f04f608e4079819d01a20f046678b37077e09ec1bd8b390d7a368c11f95e503be056c8a6817f0a3e5c1446f82ff30224a54a54423f9d6e06c498c801d045a088411585e11a4e18dc1b585bf1f9a181c0ad8159029e501c11f829c96734d745e48eb72d5206c259bd4611e1e36848ef4b1f805e09ec4a9859d099203cc31e9245033a50ec7fe8b410c3e18849ca8b3695971c642264239992603cc11c802f2ac22ef40ce8b3901a20dec1c88c5303be32840be8acb0cfe5b2c22286ec9597610c5658b1f1ffa1114c034ca1805e0dec5de839101e608e4ab0819d1672314c0ef80d1234a59d40568ca1119621f4b6585490a8e4bc431497830a313286c218acb1fbe2c7e551858519da168c458926929f22c7a59cc0d10b3a131c9f280d10b3a131c59c4c538b3a61dc26191a4963b2c7428f4bbd805e0674068827b0b3a131c11c80f3077e0f04c008b3998723ff492491df16822a8c9ff8a8f16722d0c1cc85690f36632246ed39516850f7e7e68636877b2ae478c4239ab1a03cc017837b1bd60e441de860527a60f7c35e88e50d821b64106823d047200ecabe88dd2d890f7e1de802f06f637ac1c8859d073e0f0c0be83391ff63cbc36c86a91e4e4c3cbb9862f30ee284a1dec02f06f637ac1c880f3077a05f41e18171073e1af44728c530a3d0ef6017837b1bd60e44a9391390b3a00bc6f5837b0722449c0798ddf07be23941de8ca106720dec1c881730a3e183c360954f041a58ecbcf823c87bf00bc19c859d1bd60dec1c891272a4e377c2ca839f0fd61ab4354817902e61ddc614954f0de2130c5de851b00e2113426b941507be4e2a5dec59d005e0dec6f58391224e16541cf87eb0eee1ab4aa786f109861aa461487c12a4e377c28683fd177a5e743c6836b044e35025dec2370476070c5de512786f60e4435e839f07860ce47fd49a7934e0dec89383c2a61f0e7c6b44ffb9bbe0dec35e84c70b2a0e7c3f58f272f3a3fea629cd9f0c1e530a472c8e50c1a4efa565cacb18a6203c5a1439b87364c3a97ad2f51fbd512676d80d91ec537ae079802f0b3a09ec35e84c718720e7c9ae8bc904d616e4a4c83c12b6508fe9778deb047d4f060b58171008a4e3a135c6bd2c1209aa9c0d34b267f600c3f952cb83b62d1292fd6e102ce097c1884ad58e262b528a6c51f0c2a522ca574f2fabca077c0ad8f2e8bf31f042fc4883899e220a7e6c3fb0c0e147a7c1c5472781368611595449a1744e4af2844e8f9f60e43e783b8977b0d7c08e938a8e1316543844b33889e11242ef93709567135423f463f8b7618fa4d5c4a115664e0459947cf916649cc458926d307226ac3e74ba5977a60b411d4b4783f63b725a2c78306212c7626a87868f9f1f3c5004a978416) (q (ReplayFast.packedGroup 6 0xcf448685cc8cf70e244f845cd940628141c785850ad6392c69c986f0b9a21cc93487e3310a190c99642db85b639a458b867b12cd1c763b497708cf70e2c33d8b950ad64d547258d390922128424d87050ca614945b38b712a1a2e1233dc7910e3a324433d838b170215ac9aa8e4b0922128424d87050a4a2d845b7950d16ed1c7610b838b170215ac9aa8e4b1a721244250849b0e0a194c292871d17162dd4a868b6c982b0cf439b8d73317a1ee43d9829724fd2c5e58b892e8e3b0dc42c183b71c9634e438e8872962f0b6c734838b182a2c5c541856b26aa392c69c8491094230e438286530a4a292ca868a708e3b49a438e4c158b06085c1c5879114d615ac45293551c9634e4439849b0a4a49a438e8c1514bd1c762e689b10fc61d6438e42db925e283c16d8a67162f0cf4486d62919210b6e19e83af121a0a146f08ddd230260bc542895110e649a419e838b310a1d3447382db162e15acbb08e4a85b7080443682db1451467e24d8525188d35e6c17895110ea217454589ed1af2297a486c90d14d930565458a7726aa04cc39b8de9291d243660a8a630b0a60bc4a8887324d23484c42874d067a239c486856b1459243619e838b26a612844864c15867a165c0aa982f12a221cc93498850e9a4edcc178585071660e49a984a112a221cc93498850e9a24365358a45233e392a45fc3ab18291d7e584890d0aca194c95a46f58b0a0e241b8856b1b3a5cac68a97130b9a21cc3219269310a1bd43af88be9b8f12e405386811b8e3552145c28b29c154963bf87792b5e3b42a91c6b10ddd547e25e8450a0f715e483d55118972603aa82d55929ba1ba27d8c1f31f610ba614681d31c2e05041745503866e05fa850c3a129c13b46244930d07c2428275fced11d7e447c0f990e4977f0d3c5df5149802200340b44f1584a65b0a777c38506d53b4677781ed03f23b42777d16503d63c52767ceef229207c40fd8ecea293458c0f78f109ddf478477781f322913c26784841b1dfd53e602083eaa98f504ca0587489207240c88d54c382f25ec46a351f3814a47ca9c6c60d0b8530ae2a785571856200203dc07b097a4e32a5cc7892f06184c77454a98af61c9c6f347db8af61f6a64ccc990c2a099a8cac57d0cfa1f4c3909651069a1c446578c952d62170a3f4c67d195e59448ca834d0d5a1fa430386e6a8b3626405992d52c9d4cce061959e99830d3c6604299853204aca8f513b995e338405a860d232941be33586772b3a09d49c84dbd84f215f433e84b90e2241bc3e94b0d87425df42cf866b0cee36f41a887732ede325a196c32d0526616c31b96cd0c0e2c326b5c4b32a192f3e388859f0e5e5df41a7834d266619c464a85c30fd218143d74877979e19c4341887718521ca489d4bcf8afa62247278bcf0e761ad46b54c658e7251622d6c3a90e2252a42d6834f295e407c63285c2a95f1c8499954a98b7a1ad40dc54998ce21a0c7a851ef8d062f3a10ec201169a217c10e4d6386be0a5c64b4c99995e3264abf854726810ed66b183b49cef006496a8e769ad332bc8f793d51ad230a43939840a5930e3cbf84d01a5923402a4bc60b08991336266883ca90f147c87a828125654e06094812f0031226e6638731067a19cc44d87b288d30ea423485472af21fac359889aa3df133c8f7508382e6420a63bc1bf003113362668c76917b0ca445e53498ae613e299fc62d0cf61bc2155c11f05554a460d78f589c6f60dc99286f09a1f0ca494049a7ab3a4aca465d3492e1e4cfa43ec37b252108fe942823e8e3708241ce827b06f6232c33f887d0a9e269cba6411187160c6414681111a1d06a638d979281a7034c6a285e306fa15dc3df81a9073a09bc1048dad1bbe354471b81a105664e0464b544baa82043a3edc3830fb65cf4ba6518d98e6138c84a850923194fe610483a127f150e62288609089150561fd844ca803463c7b6846323493d3e30f8f4ea7ff1db458953f7841e00629f2ccaf068a21f4bfe889b0a8e4f92989c37b26254e1e65786b12afe09e49c385470cee373437453eb87021cc46638331052655929f3c36f2a154f9639087e70d5a170a3a5c6b10e9657da948d2911a9930561bf8731198e5ff43398c14a79f5c84b044e4584e21f041d4961d04120dfc46495250186377caa095c3303908fe104837b073e1f043588e4510021fa411f93571a992ff6107938282bb0a4c1d181851aa2082c1bf963b02b90d261af835105a10aae1b681af043a0d24155415d86621cc4b1c97410ee60574a1c4b9f97fa1d4c5cf53cdaefa376433b866b0ee54efe3db830f061a189cae8512bad3e298a633c58318cd35de6bb83692d2d2b761b8838f15ba4a3c43a926924e644acc424da1871e0e3456044b79b4212da67cccf9116547be2bd95ad23dd4e561c493529ba355046e8539189aa577245cc49b11713406934926d2e7e340409c964aa7070e849c15305a60a249a7dec6af1f794e1606180c500314dae4d989d8a66f1264564532faa72006298cc49914cd4bd6249849b13154aae2498a44a52b4a54c214e3d8eea38f294ad7df15b138f619a8ab491eb1bd447a8e3ca2df026c4de51698cf64faa5fdc73f026a5c6219dc73106761eca0e1d54117f608f411d820d2716070c2e1471f8e3e14627dec6290ddd252e4a5893c9cef15ec7de4b9da79a) (ReplayFast.packedGroup 6 0x581a57ec9f9132215a457e8c4b025a068c4974afd825a26440ae81a315f926f648f89bd2ade274a57ec02f08be02c42ce9337098e3e448b7891e932304b40d1899095f729542998a5a932326444fc9219025a2da4529802f15f657542c3892f2c3e210c48d8a6d1a4a2bcc3a68afc95f762e401798391632161c497961f101e128441e8a4524e6278c5358afb31812da619c8379073e357c2ca93452db61aa435686dd0dae1fac5298595005e53145c28b18932304b40d1921913f22da44c8984316362b624c8c9911872203a5b4c15d13f248642ce8ee91a6a4f2c88880d112a613247fe80bb16d13ba690c89f9112a2c6c5e9938b0a663ba462c538b98d64d3c4d051f392764d3c5414d35b07234d2774d34f133134d64978ccf101d2016402810c959f51342e146558caa2b3a62fc6272b5d195634e8ac8825b04b453142f794f629f4c228a26825b19544fc815d025a28d419e89c918be00bc13e8d3505ee573c5114c5fa2d63ba260ec569189624ba45fc33d0e6e321c0998633010612f4778962f0a2e113a096d219146a27e432a88bf256a47cc7348569072a29a40968d8902b60cbc29a8c5f02663bc42a18add1839317e2998c5d15ba317a096c5351632161c5118a6b148a0c841b8928f1c5a49b409c8191016e04b28f9c9e322d362945354de1abc629a245fc8bf14a51c7e962871e917f298c51a88bf2d8e195444a921913f241c49e58de11dd3077cc178d3514da278c1008b4d10e60b945114de186fe39a43408d83014e09f48f99169271612e410681591bc209d477453518176268a45fc9f9243228d445f839526322c6426785790266444427c87051c96150a98cc56b14d5317e62f853318e137865378e6899c718b43d74cb18ad6274a5dec5671395195632a8a62967315ac53e4abd93ca54d453e4abb94e214c452548dba632296232aca6711b627e40ae8a3519c6195455d89d712f325e45354abb867a1cc458d8cb115b2275c59c46558caa0e2c5de465595760cf43988b1b19622af432a4abb89322aea32ac65513a9338e4e4838b112a37845358ce314d9378653593cb12f233bc69c963109221c143299263027237829a7c4a5101d236e53189f924324ad451a839514d62c642b589791c96133c09988db13ad4cb62b38a70a56b2c6c58c527f97d62c6ca064bbd938e2ef44e9521982ba27228cbc9532349400e1498d729dd3564487a851f09160fec3434dfd825e05fa6f0c33d0eda147c3da959121ea122c24296ff314518461c6935083bf0cf48778cb110061aa4308412d84fa04b40998ef1010612f40ef846f289537769a789b29af30cbc0ad87830622185c28f4701acee4faa14ec70105392f663e08185257e08348014b7d894a2df25ead09d2332142c8dd4bc9a2f64ee488b4ba58c5e572a135c59907561f040c280b519c209ac9e74b8b8962465a5c2c7c126021ddc61484591da21cfcb7f80aa96eb2f54296852b17b12db63ab897e82bb05745b04b6391ae1e3a5b0c19d14692cee292852d14e52cc63a98a2a962f064c0964b0b8ea61d844bd4af394d253ec5114ae99616299a56fc3971616546c540455f8abe53320aec19b02b929be053868130d635524f7c37f1829275e98c8a528e1314b429a87092caa29223c0ca53314a278a384c52d0a6629ba135d30108ae09aa0b3c3ab2dc21c243c081670242532a4dcc57d0d124ad24caca630a4a298210dc36f0435256e18f8a2692ab082ca42415d93f20574507494d8ad628624a4c52d14d10b6e2b48a5a82bb0b6c0ae88bf94d222fc2998a6092430dbc4f1490d8b0a29b245fcb1b112314b4531475f8a56293233dc56714e517364dc8955174a265216dc92f0716057416d8e6914d633bc9aa87050942126c2968525183230ec6fe8c5a85b70e2c0ae8a6b0ad629a45b18a61075e0e2c535856b14d214b4531815515ba33bc3828133099e3ba427d942d1a964f7c6bc8f2f04fe35020aec92f0b9a39a416d875f13de59dca4a815d117e2cec5e48b2313e219ec502475f9122283c45f875e9123283c1c58e692cee52540ae88bf150a296461c8a290ad219ea2e6c2db0b9a2434491892512422d3443992691616224449e490d8b9a0b6c48689f891231cc41c0833d11212436507833d07021cc43af8891816a5beca0b8cc68ebf1d7c53645cd8b9a24ba33dc7613191173616d85cd13de0cf439889ff13ae599444a96e5140a2f245988e628b9b0b6c507838107161734b32894f2d66279c53196fb0aca0dbc2c18c3926a517362e68a630cf61594b59467b8cf6279c5428e63094230e42928a4b2caa29c233dc5830e620cf41c593eb112a5b94c3b85a326a622c41b7926913da34844ed45cda2d6299a16dc2db0b9a19ec734892513de12941c59355143119ee16d85cd13de0e2c50c856b2a6a2ba22e6c5cd11ce29ac49783710ad639a42c184a517ae399c33d45cd8b9a2434501856b112225344a4895b2a6925362e688910d860ebc142890d140612944a68a630b064d546fc838915bd253619e8d8902aa1db490c89f0921b1b0c1d782850b9a60bc1c58a6b0ad654d44868a630b062f5c4a6490d867a36240aa876d24322bca2e6c5cd14064a2c50245cdb05e0e2c1db887324d22c2c545856b2a6a27b216dc2db0b9a27ba473c37f067a06141d1829311ce58e4b1e45cd93fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30c60e5901316d21ed260ec2370e6e0cf40ce812f23e25bfc1698d4b074e05fcc15970105125214b3e84888e6f08dc39b859d132a0cf41d3815526c22bdc09782d102fe320c43580370a921564b22848702125f4436f87b695ef41c465548ad8ad62a1a11bc23715ee22b412d4af7983a2c62456d625026622b4a1684fb0aa2352c75e81732cd911b6097817f05a2436c1694237846e124423696250266307435d83d52e3a4d7c2a898952b2e05c40408ebc8d771aec497446d846e065cb7c981904b612441d381850b2e05549b09071195604bc7f782b3057a43d428f851d2b220b5c2ad84d507b252842f18484846f06740c28af7183a298c3c4823702e605f415982c1057a136423684b1006630c412786e515d930c61b08a62846f06740cb8af7183a298c39581332c4a458411b852d0a562dd461889af186508de3c484b11c5206cc11b84d90dc24abc9de516194c60a24296852b149a0e9c1ea971d0aa2389475e95b902a24da2712ce2501020ee49579496983b589460e8caa95ef096c57b819730325be41d3859702aa4d8483880c7019251fc65593811fde05f4160851f05ae12c48784fef85a20b5c58e4af795ee096a712c00d010207941dc4af7833a0a240cb98192df20e9c2cb815526c241c406380c928fe32ac9c08af70582147426a87410bba350257bc2890b3a5f0c168c08102fd065e3df8381032e0a4c0a9832f2daa38c49cd820f03b64e041684971863e25c20cbc1970e6211d457b95d51b37298c292893095ef2bdc6498af7032e57540ce873108ea298c6b1c5250b062b642d188b1117649a44068a251a4233dc5204af7833a065c398833d07020e9cb7791ef2dda37bc14482951ac6031c06495b927020b4c01a982a88eb0cf42cb815520e23af4097975b05a5065e23a8197192624ba0cbc475033a065c53185830a5a096c16d81330e7a168c27d88bb1a962034b368e25147926b645d880d116249a456c89ad1a422874af18e6315ed26b654495e31481096e59d8a62832f065c58d84751fde05f412d8973992653fa12dc31712e62c6c56c83a726c2067412d8d9b29da26b41c9946f3191366e05b83811b361f5a12dc3810f7e0e9c0c282b305820dac126825b14253fbe1d393610192031c9c09071163605540bf8c130ff93b2697a987712592d1e5a3919a92e741c41d393610192031c9c081550b2e0e042ce84c32432304c0bf897316621f5c87a93d727c1366e58d8ad902aa43d43a6927f12fa20ac4a5942896631b8c3ea497387021efc1d3818505660b041b5824d04b6350223ad67b032d11c63c4859d058a131c92682372862141491442378f1249348b091df05c208da0cbc9730f12065c0b9819d14c611b61448361a13a14248dd4197833a0a242ce8b31033a0a244b988b707021efc1d381850afa47bc9a187d70e5211b424889531b36031c064819727020d8423a84711d920dacc0e82b71fdd3b261af825b2e760ee26cdc19d05121e2453183a71d92325c10792c102a251ac924929288db0e042be87d70e524d0c4b98a630f1222dc0c28d9b018e03240cb819327020d8423684d9a18a1424926436187021efc1b0856309b25c326cdc19d051225cc6cd8a62818705dc0619380a5830a245ea4d9b874e3b243c48e2292e7165c83881551d7a0e9c9b0819d0b3a0a244b9817d166203242cb83810b3a15f48f793430fae19c4acd8d9b234a254c1ef83fb2525366e2648477243250524b9c19d051216744b98b31858a4dfa4b9c2890b2e41c40aa8ebd025e0e042be91ef26861f5c33887292b362cc41d392d702aa25cc132860d290d2cc61af973502fd08de5988a2e818b1f041d4961d06fe09c40628ddf1a9903161bf820904e2029c0508ee9047a08dc06280189a1b36941498331180e366cad7890b28992e9631984b10f6a1da468e8ba50dd51bd6c3786f51a1a21ca2fac2770be9393e35885790b2a4c9c3bb877d2b5e393c614873f07c24b023f7ca2b15121fbc53d54fb894a268aa70c56b073254d451a40c383ba01c2050c20f0186116405092ee818b03146b154cd94fa385c51652dba55e4b6aa65c6150a3d47be2db85b923dd36561298d94a70745d476d81fb23250b3e1499383003a0b3aa62cc070e6a1c946c5890b2b5e3694a2654858dca1b74aa387b0a89715e4c6f8bc3090a1344ad74c678b0a319a58bcb172b71503639a93f7a03e02d29e7d0c50a0e48a27f3c5492a6105267798fe723aa05247bc538ba35e08e611c8ee684c7099c1318605121547c61af83512e8105260a491f09f7b13a43d9489782d6225a5c5d6fd26d20d7cba041b389623ef4ad78b8b03654da69fb96fca6af0e9c0c2835f26ae4cda5d2cba51b493cb675b90130361388e71191ba9d9350c4796826697f75d045fd8ec8826b04d46fa82d4a66f0d7c14b901f04c90b461d3818527a2566c16852f3b08e445a971c25f2cae51fa5ccd461173149269d792e304cd48667e692f1163b2c7428d4f2d84c62454484860f12153ba6138820906fe570a69ac06d17912e669148ffd1f222e649244c1d899e5cda5c2ca85094a26925b4c5bb0b6e1e3a57ed30d08ae1564a9e8737192a1f9cad086ad1da12b1605392f294af4da44e68c4b14ad26f6b6d943b158a3cb24c8ca63025b04b44c88afd034605744fc8c1d034600bc4de88b722d6) (ReplayFast.packedGroup 6 0x1140d541678b3a011447887c105265b54094938118f25bc40b38729203e06ac9a282370aae52aa0b3c59d008a0a4cb6a88f10f8204a49c082592de231e498a832d02ce1cac80f80cd032a20043ff4195a03e0ea43e08ddf26ee099a0b3c32d1b120a4cb6a87c102524e0461a8d4b18f2059cc0c840b089a065212cc5f5035506562ce8194849b065cb938eb6846f0e7455787eb0d6a1acc2a38ca0832f094c1258d95100250720cac4c912a62d1c8ef416785260de4b7883a1302657fc984976d0b820e6c12985570995051ec2d863a825306245fe4079b0320d22022c19b033a011403c833d026a051c06380c927020b4c0948079067a01140ce8237028f04d4b458cff067a0e9c646815102d60d2414496fc826b1c94a064079808a01e49be817d033a1674b2080c7026a4e041c0819519fe0e04063937d074e4b8cb9a82892a864cdc01a873b05a504d60ce804519c201e49be817d018e4e0409a815502ce2bdc168877d006e00d4a78969108da051c61685a119fe0a2209ac04500f24df4063938119c205f409a93fd29ae0b4c37b93f6826b011403c817d0526054c682939a80f301140ce807904b25114022807919fe067412c83a7030a167406380c9270204d40aa887715ee02c426382c5032e445c5fb931d0d6a1acc12e84d50b8635d45ad419795ee065c97187c10eee1df412f90f0826b01140cb819d00f209649718cff05120e043e083a7030a167409a911704ba35d41b5933723de131c1628a12826b0674022807904b203245e4819725c633fc14483810f824ff46069357049a589439e81352b7109365318289056614ac12642b3889a352c6a04259832e08dc646814b02a2323467f8381074e0a245c5873b0e52407c9794079808a01e412c9444856314b43af425980f206740228ce129060e9c0c28259016a0a2412e8d752da5097e1d3818505760ac40e294a084b333fc022424d8a5a14946114079808a08dc646816b033a01e45318ce1032e5c842cc83a7288209341af8351178e0d24b8698131a961c145fd90d90c2618742268a31149e33bc1c4852d17590936b80826d0d620a2211bc0c701924e04c1541978526054c19796d5191a60ac0639380832b0a4c6c24129a9b21ee2022c197008a0a4c09481952baa0cbcb428994832b0a4c197973b06aa0d440bb81532736076c5b2819505a600d4a6b8af7280506560bb8293065e054c9cd81db16ca0e9c0c2859d0dee506c76a8af705a20b5c12f8241006e051ca1e8c2d0bc61ba4084919682530114149832f02525a14aea899482530114197815300f21cdc0bf40c38592519203cc1551bfa2bda022c045067a08dc12c8079186201e411b804504b2067453195d5067a02c40cb87b90f6611d431980031ac62e74c3b897080f308dc022825914c6575419e859d0e6a1c9406181711c16535c0ca84c3290201e40949101049a13620caca63025218cc8808445058a1362094c7b726c6381a061c19d032e08dc02295d504b21cd4392859d0afe0cf405883a7030a11d40ca8129025e05ac16482b92b723af49e885550b860dac313820f0f6e184c06141958e6a1c946d295d5067a0e9c0c2982b02fe2b940a8819528860acc5e3826d26c65b240f242b3874e061416382b703964f44a5a4259867a1e441d3859d0a0205549b08af7019204bcc1582d1006e00d42618ec9241a446c82f85d725da56c4212884f2489011611b847102e605f40bc82b3008a298c3c4825b2c4a13ec12c8ebd0aa2151c27c42598b3a00341ee84c3080a13641a5824db0ee262a022c19d032e02c42ce8475074e4d8457b824d008a096426783dd1905096657b80b10b3a065c0ce8475074e4d841268045057a130c9928e37306e096437342bd95ee02c42ce8197033a11d41d39361049a011406482bd12e60e9c9b091a52236094455042bd887e10cc28f93d715d909360648597074e06146ba81c50422193412686930dda1ba490c84c2856711c40bc817d02e60c5c11b83a7030a0acc16082bd27a21aec57b825b2c4a1cfc3958b171d7a170c2a885470aaa351c1b583eb041e00640ee83ff00e11aee382819d032e02c42ce9843001e0034022845d0bd21aec531878904b60f74261840509b20d2c6768b9d25ea30441c7888a8d7706142cb96f329724eda238c4710d762bdc12d81332bad1aee09782d3006a37d40bf815504b511d6348847488e31aec57b84710e6f04cc12d4471846e1aec57b819714c611c405883a70e6e14b4295825b0e7e1cac58b81cb1b4a2f1c13689ad2d220754adf86e6935b4abc0bf8c33089e054431481e48e6f08dc35d8af7032e06742ce8a6308e2319c3c4984301620e9c12184910986168c20689ad2c4a1cfc3958b17039636945e3826d04d24abc372873702e2304c6348ebc8e6f052455c92550a0a48ca35dc197046e02c41d3812f0e6e298c3c48c6708e23074296852b04b6323c0b880810d761362647c00d305649bc619c6bb28c2263a60ec12f032e06742ce98430162061424884c30b4602044d683dd253660cc71282c7056e1b943ffc24f1d6d1cde2cb815526c20b4464184cf30323fba23ac59d058a131c14492472f421ffa11bc2370e6e11d419e8c1d186305dc16980351861307611b95d5033a1cdc23a8a63067a30742958525186257141698129148e5b947de8289191d)) (q (ReplayFast.packedGroup 6 0x6ee543852d14f9041e02280650266041c196838d0376048c197833b2dea21cc936926302723bc41268b39115a14bcc3c424d808a06ec197806502660cb41c6810702460cecb7a887324da498c09c8ef110ea49cc1268542867727a429689e483770cb41c68107077a0cecb7a887310ea49b493994cd037615aca9a8e1714f10cee196810706750ef645b80448737127c522433b93d2276c4f2832100f10cb60838065034628f42968a38820f01140998b1b056e0e340838a6b0ad654d454085351496318cb8f8a58820f60bc4f589e70b0e133c4088aff10ea49cc6848705285a294a03fd07102660a4c19783a12daa056c5bd92cb2bae05fc3bd873f01f601fc08380ef1216170c00c82690c964bba15bc34b00cb0114aea8064846f49cc0ddca2d021a28a20cac2c50a5a0b6c2d1404593c6065402281bb046e272cb03852522d6273211bc04503762ef40ca89cf046e27141b79607056e22544ea89c70932620211bc1bb008a273c5de81950346247c2529607056e0cb44ea89c306760e4c23d41bb832a0e040dd8b19067a1cc48b593eb2cca08dc3ea8b690cd61ee4610956485931ac464c98b6857759245cd423787021cc43eb85490faa1ec4ad091b28377065411b82bb14c22c64196833d06de161c121856702762a1451494d52c92168c53c8abb0592236a09dc567071a0dbc2c396f517ae16cc439880d093249b49349263032229b4ab186990d361b1c3648a2324d234943de805103020b9409d875b0406030441184550fea22242a283c9037613742ec432d867a0e043df819723a10aee53081950576299c2b3832d0697068c51a432d8b0e24bc25285a3116a2024398833d198e194c368861b0f710aee15d940e85935b1c398838123de37bc3388275058f52243da42378b0e065415b8237071a0b1c5388a732dea21ec4388d3114aa21dc38442c786de159c299825b150221dca858a5a846f065415b82bb046e28da15dc1a300c908de0ca82b70576035c11b42bb832a0adca078533034624e215bc3a9067a1cc4b5985ad198e151ca0b87ec832b06544f142958d621bb20cac045139229ac53082c71632065415b85250a620aec4978a45052a29fc1648c6331510b2631984bd0106113c13c8377067a0e6ca18895b1a310a5631984bd010611442278279067a41c414a83fd069652fc95785a0858f29ac58c833d032a0adcc1c8377125e068c163838d2a6a2a14538852514f20a545149635313e1c143d987b9063e000a163ca3b29c229020cac2b716320b1c19e983905920ef41968a3f14ea0e342928531157a0654527432d867a0ef4c1c8d2906590ef655d8a71032a2bd21cdcc07298a2e921bcd2dd10950d2e05095a500310cb619e8be30a4a14c45e8819517c90b260d18d5f1b350aee2258a34856f2c644f182590b0e0adc16382bb058e0cf42c38195199e29ac2d78aba858f4e844ca42bb94c614945388df914e90ade12c82b7089629ac2c382b99bf2299a15bc5873072090c15b82bb1bf20ae45388295057b149453142bb95062a2c51f84a51cc50ae62c38df914762a1437a8a28856f0cf412186c30572298c2928a7514ee28dc37a89b3144a0adc43942b984860a5453586c3146a288c37a8a6c856f0a4c85042b395560eda14ac77516f50656b63876d11fa54dc80f406580ca065411b81332e7a1cf4c259822846f065495a825a832b065449741c58b3a07145314195963204cc4f182590b0e065419c82372bae1c1414a8a6314d615ac45c989f122221c42d184a1148a444452942958a5a22b4543989f120e23bc5154259808a272211bc33906f208dc032424d82ce627a11bc2932e75071629688c682cf1c14aeb4149a2de4bfc54640c3b05e38b203cc583028238b4296985680cb019419c819480d74abc0f2860b089d0196022859d11e201e43df8065025e06ac1ce83c32cfe3cb412582b50186097446087d480cb05fc09c823700f2167402288f102ce06ac1ce824d078622dcb3f806b02b20a5479681b11d6e07146a5863d26e218dc304943900ca124475b861b03623cb401d82430b3a096426381492686194cb0382b30ace19ec1918a2485672b5c45888b524da2024b9f86d118d90a563df81e50c16093c12e82b70fae1f542be83ca849b0e743df829318f20cb4b788729049a59fc3ff424da272377c9bb40798b3a01144788167049a01e4099812f02d63cb41598a6319122b44292852d2c922f1203cc59d046e093402288f102fe01ac03c84cf2bae1cfc14a81b11d6e60fc31b948b0a8e1824a364295899e37ccb668547307e0972035d1492e1a3cb414a806b02d101e62ce804511e20ae40bf8195073a059c11b83c3049a096412d8159057606c475b85e1275e18dc03c826c8577090c2ce92af04a6079403285b70c16606422688972dfe13244a98b988573352c87182d285674abc28f96f92dba16ecab9425fa55e532c0f2425d84ba0ef4779425d84ba20fc881425d83ea2ae4891425984a2600c796424d8b3a01144788195046e0cb41268db7032d09361d083c3065a0a4c61a817f003a056c5318eb72882093ca188e750a0a38d20cbc2932daa04a49c04167849a04bc0b3859d008a23c41d48259032e3cb2126c23702ce167402288f104b20ea41264259832a167402288f107520f0a11bc59d008a23c40b181958b3a) (q (ReplayFast.packedGroup 6 0x5c6cbd9848500625fe22bec15102e2565a27ac16b026204ac75e447d8cfa44ea1b9c98112ce33644ba435d99c2087a126c5790ac6116483d421f833a057c10f8a630b2e05549db835d14da11f427a8c9330861d342c280450b4625f42be88b30eea49cc51e89dd049a55c41b9457d92fa63241c98a1c89eb0d740af821f0336298c23e9843008a12342cb8155276e1d3453684f513462e74c42891924e61f3c3e544f586ba057c10f819b14c611f42cb8155276e1d34536984312fa24a223ec15f043e066c531835d0b3a176423e8ae31992131c1628131025632ac1e1c28523490d760ce815f0336087c1e18579030a01142ce8a630b2e0554267851b276e13d42ec847b2dd25b84a61835d29724c04b8298df29e21204235946288f711ec27a84cf0b2e055428d8c8300d2033c2be970508b2023c96897b28afb11ec267859702aa146c2bc8c8300d2033c1ea84b12a0d11ee267859702aa146c1d39361190601a4063847a89eb133c2cb81550a364edc30981850f7e4c0422b93592e0a637c641847f2dd20d346f7447d8b2e05549db84cf0a3606143df857b27da11f4b708299190601a404a8e7688fb165c0aa93b7030a133c28d857b0f7e4fb430980b129721e1c27c84f50b761704098812b07d61f7c22e8ebd086602543f943c394c615e40c2859702aa133c28d93b70cc21f1422b93ec874756bc430424d88fa2d5473189af0ad22dca10fc24d043e324c2ec421f843e09344f089ed0ad2067402289d91c3a277210fc19d043d0cb62968a5a843f087c126804507460f0c51a98b105b6398a10fc19d049a087c2c1815f008a0e8c2ec832d30860dcc45c8a5f1cc628ca1b9ca3f1cc62a2a196c3730b0637643a693cd0afa0cb45198a1d0ad2638a196c32d100e398a2beca5f148228bc2b493948747283450492df143509364f1819d0bb2087c022824d141e29b451a98b114d2057cc5d8373094212441c796f510ea49cc535856b06773da4522424d843e057c022824d06760e8c2be856b0a5a398c51e457d8746057c10f8045049a0cec51a819b02be62c4543867d10c21d7a1d1c15f0336087c022824d06760dcc2c183a30ad6398c2d188b324e61f2c32988610af90e8e0af98bb033628fc1c7832d2dea28b4439815307460cdc9348de3310a1d3429585050a120c4452784b110c2618c85b433b94820f0c2c198bb151615ac19d85a2849b286c504838f2dea4d544398a1924d262ec5af8a16843f09340cd82c5031606742ec85f5146a087c52c92df13cd087e022821f13b238844f0421f843e294a2fad2a713da2a1410f8a5e8bb3066c49745af927a249449498b112710ade29689a0849b067412682b70786011451a8a0f0a8b62c453443c38a5a2a22126c15d146a0db41e183b710e649a41268a6c856f16740af819b056e0674511815305320cdc084892f199e01142a28ebd0aa216bc51d838f26aa2a0c39798df0a560f5452545af8b0616bc4f18df914d504262bc800f001a04c41f1907b02fe156401880810212121a2d7c15f0e5e449c75e855131be0f542bfc52b148915f62958a308a8b24bc66785830b3a286c4f68a851bf22a2c39791271d7a154463298df039e0f54264c4c9316913fe309943489bb2df44b344cb8a5a14ac4c744b7a12e141c8c8447ba5aa5c7223ad0c30a0e489a15bc19d077a28d41b682b714d911c6a188aec88db02d495f86452ef911562958c2e8897020c88243cb8e5e020c6b583d5096650e43418e7282bf057c53043c986da22ec406834312a20c9c500415f82be0af44a78b18877b0114507424987122f5a0afca6116c2057c1e1815d06da066c1de83b70a4a2c644398a6313f2278c27f88632dc2080412443c387160e3c50243bd925e24341b6856716462c642989353076e12445368ccf192621cc4fc8a23148a49a4bf78a6b0c6633cc33e967082bf067451a89e30336159c2928a6302be0e9c9b0815514da24bc73184910942333c6498b19148a0cdc6f18775282213fc319925f30c60944375433b91762034417415f808a06745078a35008a278c48681550ace0cec439887510f649a493988711ac2168c298849114d629b4aa5874d2b22057c655892f148a333c649867d07b261421ddca411a42287219dca0f19b22dac517432d9a420eec66c42f786320c9c51542b786324b2212cd4fb1505093657489f884370c7c517416792161942091c3232d6901fe60296491741011614f807f008a264429295d514c1041e6208d8f188d030e29689d080ff0a7c0228949132101e65a6885f04350116022825880cb274c4e78df9123d011602295d5008a019409982b7071a01e4197807f018615ac0b38e4a8187048c0dd4079856e030c0838a7b14560c7c03c4107808a01941de80c303760adc4f1836f071a041c13c858702664a3c93685350a5a06445138a4905ee02dc3298e290499030e1de89e3056e041c02280650266133c061856b065a28ac18f8d1518c61c14a168a5a865b01940228107056e278c1de84cf018615ac0998add0a6a0cb4727971f14a10cb62c382b7071a278c1b78065008a041c1de84cf01864a3c9368191016e09e41268c63144109362b58add008a04cc1908d151b3a1c1433184fb14be352cc1388c881870dbc2c38a87145a3c0c25b80c31516330c09c86b10b2a02dc28d92af0fed) (ReplayFast.packedGroup 6 0x17ec064886d011a0b9414888388193080c10286a28013278c5e98a61077a0024060c873105d00262c38ddd0a62117c36180d70b4612ac44e88310a6614941de836f071a01149369263032201440048b4d040221d49398d61011a29b458c919514d502360c087bd05ca21b414781448013014409c845f0d86035c255889d11b220841b780090182032404682e50d4903261c6818124d2558c0648a05140227f44fa87c1232a1db42ca80830c6631ecac087af2b2243d41ad8be081930dbc13c83b710ea49cc6b0815511921ac406481ff1baa53da0aaca891b7a2a2a09dc10902762b640aa836d02be2784a8589e682bf2b642c38ddd13ae168a0aac045142a28349f389d880130144255889d104220c4004413b93c6042409d8a61077a14941b6838d02aa0edc531887310ea49b493992631ac204e458c8a6b0eda200c388958128260d34a434155936621d49398d61163216b4535413b94c20ef4084858706da04ec4fc8a6702a34a84536413b821237742c385670b460e341218b19136621cc43a926d24d2217443292630272299c1cd813b14da020c19b87e302fe1b1c19282aa8213024c4e440cf91920d4416440c9819228ac5009387150d03268ca8a032aa628b2063c3a50629024e0ce80c7043e0eac2cc87c10336057c0c28045019243ac0aa8db9099e146c0b2977b226e01a4879878d019e17e4049857b1ddd03260638109043e066c0af804514c605441c2816f058a2e7406497b7039e324c29685cd12bd0326084819b02de0b14248821f14c602c40af859d2c8232340b98d350326032422797551e4e0ada0b7c1090336087c5318151008a0e14063815d02be05bc0ca97b7039e160cc2185a3116649cc19683c9163d073e1808ce0832b066c10f8a6302de0424058815f008a1674b208c8d02a605cc69a8193125e0654793852b1fc65d5422789de832b2144b3a41938bea33820b7c1090336031c2ce84c7078505460638109043e16643e0819b02be06142bd8151058a32bc89d80b519c254843e886770d5a4eb4561988b02d632320a8c0b102de2e2489d80b50daa05447c8416f81621674263846d050a3d940a8c52d02974c1c49c40c9b0ee14b4c2640c7843e33fc06381090336087c2ce84c7058a02d4bbb91a4818f087c67f819b043e16748758a630b0632340b581530212031cc218045070a02c41d587c102be061426382c50b4622cc45d880d0a5603240b783dd07b651ac05a820f203e4bbc1b586fb311503260228a0b1462336411b8af0818f04240cd80b1043e057c2ce857b19fe131c0a580c707ba032410a80b4819316640c983ab21d659046468d3528d6113c10790d925de622c22d9358818f057c0cd821f0212167467f84c7058a05440e780c7099e320a063c21f02be04240a58cff0336167426382c502a2073c06480c725aa065401b962c832b066c5318583039e0424c158317032a22ec406834316e908562cc87c1030a2b0c2b184d309a256e41f2901e839f04240cd82c50b3a131c058821f008a43acb208c8d14c6054c0b98583032a22ec40683731fc614ac4ef414b833604242ce821f19fe131c0af857b029605bc06380c925aa220c27b867b2b2d05be875857d1919052e0af821f0296031c06492d50cc213ea0a5c15f0336087c084859d19fe131c1628151008a43acb208c8d14c6054c0b5858309f6065439c87271176407c406814b222d05461d591310e5e167c531834f016a3384bbe94af203e45ec2f28dd7279e05bc27d414ba7fa10544b58a30821306740af819b043e01142ce8109226211ec87541098336087c53183ab0b32057c02285d902a2042424884a1039e11f40a583d510c219e467092f9273a4364a2541cf8212333c2ec414b8a5a3062084c04502a20e140cd821f075616643e0815f030a0424135847d19c2052c64697b72ef64e7c2cb877f0ef25494ad78851039e1914b22817902ee637c126871900ce44e20e7c21f02be0f847a886a90169052e022815f0336087c0a88385021209ac670847d0af20eac2cc87c1030a16740a9814b022e4fecb9093fd0b2e157c1b59641275a08540b990d9001e073c759447d99221ccc31683e10cf217bca7184fa84d704240a8819b043e298c0af8ce1050a45ec23e826b2332054c283909c88fb066c142859d008a057c10f8ce1070a0eac3e081850ede11f42428c8d2f6e5dec9cf878d0abe0dac96397b2890b0f540b58171159637a223ec59d2f8504260228151043e066c0af859d19fe33848bd8385075616643e08185090a323406380c925aa13e41ae82f5273a4b4405a92cf27fa193432284d305e204249cf435daeba02d20c9c12b02d63af20a8c35d02be087cbc6819b14c6064c15883d502a23234bbd939f08fa5264b2292a318ca115c7a8447d88fa5e34135415187aa45ecbc68579075616643e0818502a605440a5972127fa09342ac8171275a4364226467b89a6304a0c9c21f0b32057c0c98c8d0192031c96a84f90cc31ce439393f683270d7410f87c10b3206140af85792f1a054c9fe972102a2052c1268559275a1854268901f033611f40c9828904cd1916b2292ce86030eac3e08185196e0c0405a45f59bae32422cbd7210f1a3b1a27cc57909f213ec26983e31d7912162bc818502a2052c08b824d27a20dac2ac820f25aa51ac1f184fb0e32)))) (q (q (ReplayFast.packedGroup 6 0x6e41bb87c9120e49a42928a631abe08040588205042a34945364215a5fe537c4e342058ace0ddcc6087050f92241c934833f156a1d3448f8d25127908066af86330962443437382770d8107fe32a8a8e80cb01940db8587057206e60ca8a6a836f05b449740658126581c0b68195036e024c03241b78012357c15e4065aaea01920cac009032a2c942b3816d036e06e429981ff0b0e62e41be825b14b6312c24d8a010b4609dc94288b10722340454441ff8a4a00242b3833f156a63043a686f70e5a00241be8b3d067e62e40588093040207fc6af89bc83ff081405d8c4b03fd08164fb8a0509362b9a100c09b267627dc9ea80bb03ff361c52f41b98a6605b459281950a4a24cc49c800906fa011419f8ab5318218cc59e8e3d0dee1dc4ace956b0a92151c38f97e31c0d06de0b68b25032a06dc299809313a2149400498b90162024c97f837d067e2ad4c608633167a3de437b8f97037238f43b8959d2ad615242a3871f03e23d7a0dcc09314ae2a420cac533032a29a20dbc16d0126247a0cacb2502da24bc1de8a6700120cfc252837d008a1674bf182bd035e446c263837d1be21c449a186710c56179a0c1c9f530ee203a09dca19124a282c4e08a1b094204ea0bad305144105b60d1800880cf019c03541659422286c2e9950082bf18cca8f41518ee205d209dc5871bf2203c32c412b8a4a14b463f41118a4a14b462140cf96fe358462d40c79ed2523a05fc399072a2cba004c009146902863108804811b053414c40098012042203cca17251e286200bca2d1ac22892004c587001202dc1c6819124da21cc02297db26d50026049859d035628d403c80a1011a005c0048a5313f2278c8b48d69171202f64a48a62816706bc50d40798142024c0468017001216740598083097a01e406389f90f0229aa03cc0931392161c0c0804514da294c507856906da27e453489e3064e16ccbb5971302da060c03c80bf017a1a8434f8291036d031e2bd8dd92efa2b8cb3388d70b3e19dc335859b08160d4c41297cc81670234049804501661234c2189c914a6030652284930b6502ce00b800903fe3764571874d279a01145318109141e32cc51140a1811a005c00480c70d621fdc13c83a92b3e028404184bd021e6264059803d2b2e36e403540a184f223241088111019e610c04980450142161c06083bd0922168c2a18ddd1a2227a2088c6b12afe15442a381b90c5a56b437440c7802e031c004808d0221047ec218a5d14be2b7452d41118222024c4e48243077a047c5358c6313c5047e52e870b14bd044613c84bd0106043cc4c857b02220ef41b680931392161c13c8a69032629b453181a9064e133c511971328b20e8434b9332822312f4041966715c64ee458140c78012005c046810904f20444063813a822304442b48a52822361a42c398671bba4aac2d140c78af63764bbe872f161a2b8c5b4859f069a0d4464b84d129d5023600b8009008a12e404687e902a2020c1ea844b02560444acb8451089250e4a25806d0c5e1c1438c87432f5a1344b8e811f018e0ef40dd82f7055d054652282030f4a14ac531411181060f5409594310891030613c88c904220304358826703a21f7402292dd0562150c93d8d1114f61fbc2ca946d0e9a0baa050ccb11382274c4e8870f0a5a345c0af408d8212028400b800909720444225808c82230444046c9f9008a161c536818101262a544f18a69141e0dbc1008b4d1a2262c4193887310ea330c5358a631c5a060cb89816d10ba219405f80bd0cfa133c04686a10d3e0a4469d94190b6a06dc697953c8223291453687bd008a06042958a6329d227e44f18a0f0222288a050c009002e028413c84b90af2054404183d5032a1144224862f28621fdc6d284d11a8e0ee20a8c01702ca081408483bd06da09e45318a6d14d25e4c1938150840b011450781938a8a29b20b2c009002e0424c5d813a82a321cc1bc8d188277090c0228a0f14da1c2c5354017946a299c09d8109002e0022095c08309660f5422487c1099e1654b8f819507fa04ac086c1890499005e4f18587136621ec4388d3114a626cc439926d24c604e443a9273021a0dbc2c3816502a21f040c98a63099e16541018a450106065400b8189049a36e438f846e840714d45344193998a2f3c53e415182a227e20b2c9b310ea49cc086887324da498c934852d02ca29a45e78a6a82cb1424c428165151505be29684548277299c084816f0b0e01140c989e113b204ec69841938b0e26cc43d88711a62294a0b7c10902de278c4d9887524e60434535416f82de278a0b2c52d0a561424c42816482df0024084816f008a283c0508a63032606540ffca69039f14d4522419581060f54259971f08920ff496a4193936621d443283cb06de3324a74811f14460a3418c956882df26cc439926d24c649a4004852d0a561424c428165179e29a20b2ca89079629420afc9cd1b72270a0aac569138d04ee1b68610819349b493490352e7d002651a8109001204ea060c6b12a460a542ed81b88013278c53083bd001203041b78ad90b66294c0d7807980f2119410e40c1877a032493680c081930e3460f89f924c6161c1c68191077a0dbc361818101ae09e42928533019229b446480cf03fe0554146886d0f7629aa0aac7ef274223b2064d26900a206043de87e30fc2) (q (ReplayFast.packedGroup 6 0xc643a28258821f0db41c78337043d03062809649286249ac1d08a22813f0874062808d097a020c03d806504fa027c08f9649144629a419b86331a15027e1b6821d071e031404684bd00f6019413e8a69012618cc4fc8a6b1a565f6432986eb0d2e4994ab1408d813e159406280650182023434080a7097206dc087930c81830a7c04f8569018a0a54032409f94da0314032809f0afe047c0d98a53013e15fc08f821d071a243403280c504fa4aac2d1981730f6632445880b70d2e1d34936826724c64b7409c80c106e2049c049851f14f9049e0cd828c81830194062827d0181047e0b18a0e821f156403d8a0f19ae29a204fc065018a0a7c6e3809f14a503062d1981730f622c4a6a80b70d2e4b941338379144d027e1b680c1043902362b498431bd62b6203dc1a3146a1e440cd80c500ca073c046807b0ad215ac04f812d023e0824126409f8352055203dc065018a066c0e7808d038604b410484bd01061e4413e852d141e0dfc6da80a51b06298c8389385021e027caa0938f08de0774037807b024e07643c38b1d07de5e0c26885472a5904b61c6808d052209c40968a0e838727544e0852d15ba058c4e689d30366227c58d9071297e01ec6e841a9958a2ef2046c32706da03140e7890d0336019413e89c9071a3444ada85330a5a21cc9348a6d03521f845318a6b14c2288c3a6884b070652a4046812707f6070a08fc20904fa356c08f42998a5a624a14acdc714a50a4643995e284e31e449348271225629b208fc20904fa047c57d867f0fb50a36529834b14da0a343fe428f8a5a058a146ca45018a01941468a0f30e6096c4e4428d89263882138ca01140a546c4fe426b86da552212dca53148a124c4bc425986e24d6a0d9c6811aaa06cc0538522849b286452e837f1b0508de10d83251aee286a049c0c500ca09f433f885500ca19fc1c187d50e424acc2a38549268e5ff4b3b8093041a170c31386e90c1a26a44ca40c58346031451a421f864a0ed2062ca67018a087410f9319018a087410f856901e6294a10fc58706da08dc10f824d04b2275c733425994062eec4fb424d843e08dc5c68491071a0db44fc839b14d6229472588750e2e49cc7b48a60843f08dc1b6821f00ca09c41c68587014e2e34248839b14d6020cb188cf4847f12447b4423780ca0db4434821f93ae16ca079c86900c90316533821d01e603142c38d31116649cc4c68a6a818b283c079821d018a04b41c6897914a629ac248839b0ad634e472586530e0a54344ca40c5871a161c032821f018a610c6bd89d726a5087e535928b14d903ce507821d0b0e087c69888bb101a08dc4fc80f300ca378444d8a6c846f087410f80650ad21264c0b80b70e0e161c6078d30843f01945298a0f292a41d458c421d83362722086c10d20f5005e45988bb24e6203466c801682a318ac0a84197865e065a10ad3cb117d081611f887c840314045cf41c7b1762c3a0dcc5731bb506de25c8a6e8367371ca8840bf871a02fa052c0a51dd104b6280812c832b0d4c6154183830e4fe20b6c7672721002610b800882c70a7c4c8413b82360a72084c0a312a902861cf97a681270e0cbd1406593c6002605081090b0e05b40b1856b001201944978c93077a33e42d140658b0e24e445c8a5a801305b409d80a100ca024c00488610cf219b40c1930f0179060e0328093027612c40b183770ad63da4483816d0012218433c87c70142042402281830a5a298cb8297ad24d2161c5368d2515e6056c3a683332855060e0508a6882c7060c535809302760024032857b2ad619ac1be87d70e721c9c2e1862902da0424497816314a615a462589f882c70df413b816302fa35949c5418382760024c5c8a6a8277299c0b68109027637fc497413b94d604ec0b6859d098e275c058892f14a6026c7c8413b94ce0194004837d1b560284049804514d2283c2968a632e3e5c140b58e0914d20f7c0dc40a180120cfc03297df012604242c3816d036e0284c608ab50e0a1ccc391874d027632dc6af914d07464a5464985a3116222cc9369273313e533209dc58714d615ac45c989f120e49b49348b931a4a281452f82770365028608481b70b0e0ae400480652fbe29aa049ca45038e060c2b5816d0212161c0ca88b324e6024c4558a688127060c2b58109008a00240b681c70b0e02843e38093032a22cc93982010942203c1bb87cb116a20a409d89f90d62565413b950519bd080649288ab1271071e0c1856b02da04242c38009067e374c382989f122221c40cac5a3094224ba0c1c0a102da042400481951256293cc5c80b1148615a404d818304ee3db20cac1950a8602840b6804524f600241be98b9008a5f8c29a80b102964a420cac04500120194084816d0142161cbef833f1276374c2508a1929de06bc03b90f7107609dc50140a182da04242c381950142292c6fc892a8143011403281950f8e02840b681090b0e167432e8937094208020cac00900ca01140ca8a0b1496293cbef837d0af618f45269555037106560328045077a081431e81c7032a06bc3119122832b2a043108194840b0ef40b6800900ca01142ce97df04b208060e384c88143285450c8a0b093e02820dcc61f032b06bc891406593c629845808b2500ca0024c608195008a0cfc31987930bc616e42db8705156a1d342b3816d0126) (ReplayFast.packedGroup 6 0x5e640614155802e00244ea41298012041c09489bf177a2c22095c107001204a44df8155161104a600b89d4820f247c004c587001201141bf89f902c60e54094812b1726209c421891b0a4a14ac0ca96492a36041c0dd8a811ae623841498baa820f01141bf8017176a041c8018c4c832b005c542412b926e04a600489f902c624bcb47934f0a26159c0ca8128801327e4095892f1726210c48d81972d1e0024996856b026b01947348adf2f322a0a004c92f1726210c48d81972ac602ec6c3968f107a04ac40784a1038a124434f86a10f7a161c0c0800900ca39a43ac85030ff2114c09a86892be2305a09ac49124e604d45ca8b672a323da209ad27308be47cc1ba87c9026a563a0e2d68f00ca39a40ddc52518b1065e00b8a85125e04ac9a785130ace08740cac52d02da005c0328a8b2f322a220b6c01714ed04ae49789f9018a005c5c98827017620f44219273123604ac2b5851314c6203c6288b711b0e558c1ba80090eb21d7434f87c90f9604d638a931f008d04ae5c98843123602ec4138587002e04a4b478d87189e31243a9852500ca31349b781068253209c00b8a5e814324f400bc0a1002e04ac67f815c81431f040b680a1008a0ea4b0e80f300f200bc104837f025606142cc941d02520cf409a961b2b723af40b592a5203e5c0478a826c8253338405a93fd11d103ce1bf832f0252065c1498c352daa31da050c017142a01e403281bb0142005c0ca894d1cd2160c26e85a3116649cc68480f31176203445a880926aa0d0c1c481c52d16281a0e2c01709ba02d434b86cf0f3e2dfa0ddc0171432065603c816d002e01942348a17018a2242050c017014228220b6c079002e05740794017825602f4050806500f2005c648968b19fe4f946708ffb02da06540328e690a4a15ac3a68583053e06ec5308dd7062e071443a887b24e621c42d1852b09220cec64941c591fe2cda0ddc9232ace249a0cac74d00ca02f49f28a2d2ace280a00bc12b02da299c05e82012d1601e40328e6903ba15ac14f81bb06da160c2cc859d177624bc2528bd705f6168c1c48653002e28840ca835d224e51ac0e2420180f2019473481dd0ad60db42c18201126e27fc6678e66840301e40328e6903ba15ac05e836d0b0624bc2528bd71cce0e24b4589f083bb0a7c05e806500f206ec53541c589ea13e20ddc3ab2d160e0c2348ce10eca08020afc94702be2a4a0c8c66f03210656084808f2f8905be0628a630a4a168c4c1849b17b905b60508a34825701e4079c0a1262903160178064817b01e4032802f0179028603c819d00ca05b4137839f018a00bc94480a11cd2167443484c7032a08246a8899308d203cc26e833302e6071426c86b525a50286032816d04de0dec050816d01e6019406284dd005e298c2c1894d0b4622d4404839f142a285c7a781c481e706740b680c50b3a04ac07982c5098e019413791a4825704ac0b680c500ca0dec0178e6904de160c050816f065a2eec0dd41c5841209bc465416f9cd214b4540412b80ca0dec0b6826f014239a4061806502da36b40bc831706f609bc1c8839f014239a4017812b0a5a1494456816f0fd64d143a6860d0f160bb49d386fd285a2f120b7c0651cd21494296852b02f2160c2a8816f094a168c458926d1c2e2eb4b8e8bc482df151c2a88065005e071426583d51a8d04ae0b68dad062e39a4062839f02561fac3a682ed0a5a2f2a095c55102de5c74095416d833a01e410181dd1abe05b2101c20303ba0314bfa82150b3a0b1426380d1248a3ff410f89c9017624ba10fc61f140108767348064842b167406882c5098e3ff4102cb41133d080e07981dc840316645ec41dd833a27e4535856b018a073c667880f1391073e03c892e82bf02ec56640c5818a019419f9312818b03140228339262503160ce80c50d6220041028064818b283c03c8065005e057c531852d018a28020e1c3371b9d06de2848e9f20ee07cc83641b3a20a339c714807d1dd906a65b689ba83470cdc0cdc7730f6d06469a8896082db5f7c4ca415f86f64e22096c7af29de3502093d58106ae05b41a6876d1006521c87a872d0fad047e877958106ae0d340b6906f2ff64f52087c5511c6503164e88a2b06360e5417440c18402300c3ab8ba281670cf46e0409f93ba06bc5044093829a302a046c0b313d9020e4838f6880f726ac5f74079834628d403d819b00ca031413e808d097a024c04182091c8a1d2c46480b713920e342c3819124da21cc53583711e9a0c9403c408380ca031413e807b011a12f4041809f0c66599c58a92c527c1027e10e8065018a023413e807b097a024c534828f14d634445074093870619fc65783450faa1bb437885470bba1ab4acd85c32e9a1bdc1ac87ea811b066c03d80c500ca0234722874b04fa082446489c9071a161c05b819124da371493d408d80f60314032808d043a4f9413e8093267e096c34080a7036e2bf46e34093892225e2046ca69043a01ec062808d051e283a046cd11053214cc1018a4f1ad2291a03dc1a3146a0194062808d00f615a45298ac517a501ee53680c500ca027c0d98093013e0874046807b018a020c0af84bd2cce019413e80c1041209f45078a6306fe36d410a96d080f701ec5344093813e0874062808d097a243403d8a69012618cc1b68065018a09f4535810f1446))) (q (ReplayFast.packedGroup 6 0x3f6422293d31d1a1f9c0f787ab1f9d065e0ca804b17da18ac318816d03c218cc0d380d701a20a1c5569508832b2fb4511404b81ae18c40b6804b01ae18c40b68633075e0a1c0ca8fdf033e2d020cacbed0c5618c40b681e101ae18cc1d78287227e4bf43c881950012111421c8ee707724664b08817b237506565f691a5093a27dc0e98a20832742748cc850714c505b60b6816e830715dc5ff416f8752534a0b6c3472af5058e1a68fb482bb002461b41558012069453241358cfa33f47c1903f2a7904a60be87b88223044454c870d153904463878ad4819f0e341db887524e6033c6374107820e353c8f2879b24a1041e38287951a9e1e848f340c988f25302063d17922e61094004917922e640c443f84e32571031671585c281872b4c56d40bd8f3a1e848bc40a18ed2359a03cc3a103b25014b6a406580122992022cb0b035100be2c58c74802f26ac594400980120314094400980ca0284004804501864c2c104827300f20e9c0c2837f283a36d46d282692c0219fcc21802f017a031c2c19289002e2e742d188b124d20eea061c0c90186031606381071a42031448e410780ca0114004820900f200bc05083a7017a288a064c0c90ad6030c03280450012082403c802f01420e9c05e80c72512287451d8163125103260618065008a00241048079005e02841d380bd018e4a2451f8a1d147624a44dc83930ec212944728a328187030c06483710ad601940228009041201e401780a1074e02f40638583002e24f4517824915090326032804500124a2408340c380ca0114004820900f200bc05083a7017a031c2c19289002e2a2c5208a2f02ba26e406185a3117603164068cf6817b0dfc4738e3102a60cbc5b28aeb2d7902860328079008a0024944931481071efc0c180f280cb283c03c80c70a56019405e80c500120284094813514d60dd4088837b167a0674041856b018e160c66785a3116203244e44083801209bc1ce856b041224ac48f8cf12f361244041411194d601940178009125e05540888a4482ab15ac51a8ccf1c3904d6032802f132904461ea8273220a18cc258807d0fca4ee422340a1818e14ac2c18065017a03140049843022204d449780a106f62cf40ce8c390b4622c406489c71776273a050c0c70a56044449798430142055451898771c3905563198c9315de28d2050c0c70a56044449783753086160c61c85a3116222cc93492730f921c1405083370f661d34aa58a34814334842c18017077602845144135818e14ac0888a5d1276399445888bb019220344e9819d026a28fa088d843018e160c0328009002e29445458ced06ea05542d18273116622ec939880d0f921c14c6081111481031603c80c506fa00241ce806504de5e9c0b780c70a5a03140b680c7145659240ce89d082df031c29680c50012019413797e1033a05b4004826f2fc21c6c1048939150227442528cf12f4a0b6a0b6c0171511058e1c98761094a6322062c079043a149403280c526de2982062c3830a5a058c0048017147a2cec2d7857b10d203120b1c07902c6005c517893d14820e24004801700ca031c2c1852d0a4a2a2453b8fb92f322a140618d4882c7005c03280c7070614b4292852b151229dc52883370e5e4d1c34286730ee6363416341118012005c11b8342818b0b6c06281111501057600b8b84826b0db4b75412bac9225ba088c67f1d0a379a063c06500f239a2004c00913f103162c280a1871e3522004c12b039e028406b800902ba01947348a3506da09ac43a887b24e621c4732852b0a4a03142b589af14c2294c11f8a44818b035c0328e6900120574135887b10e202847328585072e21cc93487e331620314063858506da4a840328e69002e04d40c998bb14d5031e61e945119d230ea062c0d71cd21494062886918b9031673298a6814300240ce807900ca39a42c180c50012057408883750ad6005c08380a112a2547443a849124e6031c03c80651cd214940b640c580120574088856b002e01e40628a630b0604ac0838ced2a39055600b8079018a298c2c18a5f17762a12088c11100ca005c4348a8a822300240ae801700f2030c0328e690b0604441c5852d02aa0284a8e8d490936315c62a8ce918a1028603c80a082ab160c061801700f202848cf951c8257067400441118012067408340c3802e15a452f400980f227244fc892f00ca39a408880c30b0e06040048b93104e02ec41e8843123614ac09487bd2c92361cc55812b0ad637ec28187f908a605543408ce70562287c93b8a3082ab209c0328e690176361c6fd874d0a56055452190a5146505560328e691726210c48d98ab104e296a095c06514ba1a0463781b3183504a600b8a6c822327e403280c30b0e002473488cd19d261cc088892f0176361c3a98beb18ea0db450b41118b0e005c050810718ea0db450d4107802e2902061c9f90252041c00481113072203c5c9816d1086246c2c383950fc61a5c061849100ca1a0453a812b04f61bb2095cdfb146d04a64cc811180ca149473440c3818a298cb2498150b0e2e4c41380c324da01942928873116231145d988a524ee05ba083c0090b3a041cc5c81aa820f041c4fc80c5104e62a2083c00900ca39a42ce82b72cee0f4c0d540c3904e0442004c009159208740aa81290256041c00480c319622c244df40c380ca) (q (ReplayFast.packedGroup 6 0xd3495641538e5e5df436f87b8823f030c33e830f0dcd026e04d866b0cee068c032857701361b7c313959d25b2398204dc3370186047c04d97fd073e0d142a58e2b0b86189c0cd411f85c6030c13c8065074a12fca1292b30dce1eb408f409b873e0b8c061809b31721c44b28834f069a0d44a26819d0b85026e04d81530e5a09dc0d1419d838609fa0a9c0c304ee1b9ca1283372dca130a04dc0c304ee1b9c171809b16621f4c1a88cac8137030c196854b0ca208442bb82030a92084c2de85b904ee1b9c05882e32efa1c040a981c901360cdc0ce943b03763ca479281f71e550cb606182130b7a09dc373977d0e024accab583510ca21564196815389860f240d5817702a60f2e6058c128793130c1e483cb0356054ca8143cbb02235b420543c9889a625c0d5833702a60d92196c0c3256655ac13b86e705c65df438084bb06590efe30e8a44865b16e41f3821303920cdc13f8351069a0d3c3db877512da298c196825127e60c2a196c0b104da51041df83c9065a3d547c381f71ee10f261be852712610efe05883bf07870dd452943bf865a3e1c1afcf7b066b1094522432d8a0e3d1c7a181f71e7d09de1cf82e3018618b437286270b8609dc13f832d121615dc32885530b5109de3168627073e170c17180c32ad6631413b83bf066a152c3d393bf06be19421cfc7211cc215243e9432d84fe0e8410886510a961f4c95987ad0f4e0d3cb3442e385c60192187c6270c5a030c67e96510e420d4456742e381861ba4313862d0dda15dca1292b30e421eb43d3834f069a0d442e1830f277e09a410993f2825b54ac032411f8f4e0d3c1a693be8187019417186d70cfa19dc061868f065a071ca3c83e7025a0b8c08f839f0fa204a21cfc11f0aee2fccbf4432d85c619f419683c30e5e1c841cf959c878705f4b72432d85c619dc08f80c30d1e113c22893b90502003439093b10372613a171d4250786351408f80c30de254ac0d2827e857b0cb4522411f818615dc2d4868f0c661b4c36d81c728f2509495981350f5a0f0c3d3834f069a4c949df952714c604b40bb8171023d04b615e8a44823f0b8c8c68a2481871b5403284b5097e54ac25d881b06fa15dc95983532efa0f2439683e70786331c36c86dd018651e496e860f0b1e047c36095a90a1a04b2061c0c30d710f2636a83bc87871cb483543bda84a019214dc72d284907761f5881707d1033e35f85e9276a13bc22b83ea8187104420d918680d301a49dc4009801229cc38b8a868013030c0d3800881870024067819f0185033e5cb8b5706e2033a0cbc15b0ef60a6c9db8196837707740dd409b81ae026a1ddd33f1b4a495a10ac34d04d1026e1ba809b0429077605d81dc876b45d4283909287572a1c3898a74820316ec08043a7a34e1b1c8d443a58aee01920aed3e129ba5b4a04dc203013605721bec37d14850e8e25d8633088e1edc9d8989a873f18cc25d860f0c1a326c5c7439da64a617a1cdc39320210e5e1ba8a32872b4a0449d4393922e0104c6143919412281c50d8a19072638121c5cf1b0d8a3c7a1bdc37b209a109482b437d86ea24aa1bdc41b082241421bcc6270c5a02d21bac09b13c50dce7b38f331ec209be271826e86d71a0c6454365806e4f1a1b1d33907d200dc0bf435d86ba46fc21591c086bb109420f91d686b3476c1ac91eb0d96478a1acd1db06b21b248f043598d8e476a1a5c34b1d223f240f58fba86970d2c74581ed1d110d2e0fc8fb0868f0d1c8ac81eb221d0d1e0fc81f321bd0cee80081f91f850ce688d988d2fce3b2a196c32d085a10ac20b8f0080e301c4a2b432d9e1210c420e921e862b012ca644301ab5243f217dd36d08310bde72e91d285db141428390ca85d7452c0f681ce85d30d34b29428da97e0b542f2828c80f7470c8ec84631ee9005e00b807b165d0b9619795da85b70d9488c42c989e605ac66442c78b220d64104820d16ba534a162c40310ce183c589403d807a137a15ecc81084e10748c142b9afaa10742189192856f14449f48562856312bc0ca42af86421d54ba342ababd2247211bc6c9294608da088c11101850a768ae90910a1645c214cc94b14bd0a56af38ca485230d8c00e82cc851f0344084428d80820fba13ed7d328fa553a13dc44326e9090630b824084e31e8c12d424989ca0fe4424824884df109443f929f049900260048b8284d70024604417b801205ea12dc0091b25096600484a8849b002429c4249801214ea11fc0090a7d08de00484ac843f002429b421d8012150210ac0091609080e00489348403002425341dd80122cfa0ddc009158d06ce0d981bb03da428c28391ce83a707dc0f890e4839f459488f81e923c907166b885071c4d06ee8a18507210906ce4cd90fa80bb0174a4840d5836624ac06a892c8367294c0d4c4971489065e34a870281ab125c49740a5801e003405280d4832b15dc2d440b58f861f142e1404b80962fb4315863102da078431981a502da02d45f6897503a6069c143913e816b05b4491404b8c5618c40b6863301ae012c0ca84c1030615dc3ec8289039202d455680d1013e3eca05acce1016a1e9c9e987d2832b012c06b8bed0c6205b43198195032e0eac0d0828710b627ca0cbc19700962fb4315863102da078497e8591034e035c0688633050e2ab45938b2b165a3f1424e865b1faa) (ReplayFast.packedGroup 6 0x4842225c37f047910c6c108c0b0681033e2c780cf2a2510b6283850521a510ae8c383df232510a62079182884f29a4530888f14d5109689a83df2265108691e83df24391036206862484b3103412c424d881a093211fc40d047d0f4620683d0879b10341e6421f881a087a10ec40d04390fde20683f687eb10341fa4201881a080220fc427148910763108a4480ef01dc522407580ea291220dc4a3148910662108a44882f10b452244158a5e2912209c5271489104620e8a44881f106c52243f9882e29121f2c41314890f7e2088a44877710c452243a788562912176c2ed074d0c5613983ba85b70d9c16d40a5814a600a162c12705890ab630482ac85230d54148427b8bbe09ea145c18105150c06006927483bf2f7c32b419ba90262cc18741918bbe53e2067c5730b1e41fc26798c30c2613dc203800d019d057e0c8815e824f0194ac193ff0b2a0c542d4812700961b64a058aa6824f1db43db817303be0c04032876d0f5e165418a85a92b064ffc5f681270792147ca63819b258a367c36e85eb1d690c5603293ff0b2a1db42a490f50a3201b4a2a804b26cd0c06032958106b6560c9ff85950eda314c2b98989099e502c18042c3883e29120efc1df00c90b069db84cf2b25077e3b682c10586012c9ff860503be560ca13428782aa0a1a160d581069a0d5c160833d05990b06ac0834d06ae077c9ff876d05825bc418a87b685830b043d7804b0c0a4c8a1e9d2b3132e1f4a086c4cf19a64edc0a7810c879f0cdc0f243c98ece51f21e3d2392176147c2848a62874f42e4284923086f71bac1bd893687474ea42b1437ba33a0dec1d3439f9fce54f4245851d08ae527a1bec50f0a2a11fa1bdd19d0d921b2c8d843739fae3b7c06e919a86bb185c0378e18846f3f8c11b8e8f1e510d4626794070ac50d1646e89a0865b2d0c34e8c70861f10a42288a4485c7125452242c988ca58fa15ec55909ae2a5c00c42b9803a4beca5b846b26010ab621c8f9e81435314198810f2c5202846864045808a24ca14dcab32b5d08de06e80db1cf9072622782bc838f01ec7b784611ee506e62c784cf0cca34fc44141af8d0212d4c6541a3899e50ca0cec19d24a61e5c92e419d8f3a1e5492a419b8136568a0bac7b3286e1eda0a9c58d073249b4934973f0fc262ac09c874d20fe298a0a0c65f0d9904d61d08033023f5874079410f8a924b62061c58f1a65026e03285770372047c04d86270f564eaca1287d70dbe567408785a88137047c19f81350372026c03281a52a5613040be81790162054c28082c90282030c0d1819b033a05d40e184e513c6071c1ba81af1465071e49481af835e0ab20e1c92506ea28320cec1bb1261066e0cd8f7d084e3a020cdc26f086239fa061c065037204d40a982c902821a3c0618501034a54ac058811f02f21e441be86c3047e229c468819b1e6e3cf479c85cb0be618920cdcf97047e229c468826f1f022c841b986e31efd054e0dc8a4500ca15dc08f833f034a04d4a9580b102a605f40dc819b038e5df46ec86e310ce0ae20cdc5770f7e0504214861d0b4a100c2df85bd0339054e1a98e6b256505061f398370535047e09a81b9013601940d2819f2a561304061811f0c5a189ca6e80b1028207240a986df0dca066c1f39425079e080c39087a70b86084c11b81c32782564211bc0d1046e46248c5913321da3f4410c8ae0846f08dc1ba83c7133108de58389f6839304d40a0809b00ca0694a9580b1023e189c31681a7037215dc0cf84c101861a3c2d481c714c6154c1f382030dc246e43a682370292149c0e442379eca107c7b042038aee080a09ac1b900ca62ec25a81351a25080ea1292b30e420d44a6741c38372189c032840314c61b7c37294250f4e3d8c2828f6a828306e4522411f80ca06e4bbf87b90f6e1cb408f84b507ce0504a178171077d050604d80650f6e1ee4396820303725dfc08f84b507ce1694a9584912762069c0d2819f09821e4411b8a6310ce4d8c0e1817f00e60194a958a4506f6050417141c9837628444bb8cb31305050629381c902822892171c149123e039c4148879138a149c5528cd91531070e0bb8e090c3a070a11bc1b900ca15dc26080c304ea1dc433592b306a219442ac851b28b647b2101ccaf192907260e490ad082242e20e4c25b083642a20a4c149123d047e04d80650f721edc9d8819f2a561304347881326c6047c8a481712b0a3aca08fc0650f721cb4a9584c1039206e404d80650f721cb4bbf811f07ce1edc34788672762204c9b181a714c613040e1835d1206457c0fb81e922b2103c8a841c3943e06cc18d831f16a106e604d80650aee0694a9580c3097618cc98b8cd50d1e047c37386770cd606e4bbf87b90f6e517405783a2837302c40d3868f14c6067c260879102fa05cc228955904fe090c0e183ef0e5e06e20e1c44f28621034a7e98030c26070c10182e30a123c5c78e8f0d046e3a52171ceaf1d523a1c755823781b608da13cced30a123a82101c20304f20b8c28481f921cd0b8e845908f01be08da13cd1670a124232101c1f30406142413bc1eb2241080e0f590768387070c10181f31e8e14247ca42039d06142473c41c39eba14247a041bb86ea29520d1c1a30862109c82841a39d36109474c419d880a004c00a8d428337026c032857701861b7c31386e52566))))) (q (q (q (ReplayFast.packedGroup 6 0x5940d5c1ab0f3a103c8ea834f20b106ae8f484f520c9059691d840f24a5057626284950836057491d83df24350576004811116ae0eac1b8870f02c9051e0ad814703560574281852505bb0d94c2c41ab828e06940ad81ab05ba0f4c4238aec85bb4bc428f85250bbe0b720d5c2f92c99057696e8b45080d051e0d282c929d2056c006815d02f260446bc814707a6140c42392dd1721051e14998590a4a4b74660814682bb00340d294e905ca06ac237863d1aa612d437286df015a08ec29292dd02b911be00681ab07a5106eace942487a7148c1dd841f242506ae42398590a064b7457641a582b612a4032858f0cca030c25c85a90f0653c40d285750a86101c0d5800d302207741874381882e0fe41618ef486d715f453343638836341a1a7c4e525cd0cce8e7827b23790c2e99c83eb0abe13c2165c2cb1c720eec65a42cb882e0e9c65c42c980ca53a40ad858f05920b2c2b981a50cca4edca89877b0f064b74203800d037205fc0998cc106165ebcba88eb286174acc2d1836b098906e6267858f02b64edc2b9832f298605e40dc80f685970b24a74815b05960cbc19994bb2b324eac0d2830b0a3e4ed41df430b8d2a15dcacc93ab2976163c96e8407001a444c185851d177e135487c92b28617101c00992dd0aee1efc2c7934106a60e0c9f6845d1a260a2475a42cb859253a40ad817f156e0c2c1df92dd06221e0c203981105963aca185c30b069e147c73784b8869f177496e884f0c120c44c0886350ef60e04616430b8b1e0c2c96e884f0622604495b8c2c8617177428f851b0ef630b42a483d28593163ca74815b090a16a40be81e70a3e2cd43bd82c90616373473783d286170b240ad858f02fa079c28d85590a3e1e0c3bd8b35090a53a41b1836b25660f4c1a7834d0bd20c2c951973908510d8e164815b02fa079c59a81a50b1e12142d4819f098a0d8ca9580b106be11bc0a442c982b6163c0be81e70a3615742ad85590a3e1dec59a81a7034a12142d4817729d24af461685310d2a178c149859b2bfe0b2425a837f0b3e02c42ce835f02960ca41cb459f925a278c331893a87030e042d1459b82b60cbc0f3851f0ef6150c0d28d790b1e16a4a7484c50b360dac95b459b82b6163c28d855d0ab2147c3bd832f02ee0a4459a8293257a14c4c0985e3069a591429e97390b0d15c619781a502ee31e4169834d103e14f225fd0bf0a1248f224dcded093502be2458fe70912564422b80af0ec50e261c48f7688df12fc4978073095212441e18a35071a24842cd80e6817702ec072cd1b00c902ee254859f08de298c51a89f9071a162c25d8491017601dc072446f8b3e12a403284b50922049c9ae8a3514a627e41c68a2314d20c842d683752a5611bc53585711132345463e8a0e8b5b0c8405d882a8b4715dc4d3459f897e24ba2ced1e923960f948ea44bf897e019224cc0770931166e4148879076d16662c4838f24ca552a175c2eb21fd13b627694bc8b2f233c20645398aea513a253c4a705860fe48fe416f8c0a18f431c94f5004e05ba164c5390592103c8fe4595883606a452c4587a31e0f7c8cc45258a4a104420f92028b0b45cc1ef91748b07160c77b841123f1160e20f83df1dfd15fe9f6886682df2c4c0b7940a8afb106c497457ba9f213c42db855f0026101a2bccba9058115ae433947929b64a322b4d0771d5607ac84643ab875628622b3c58f255e37cc3b142c98a72483a0e3c31f065228aa03dc07b0592071a2afc5b907c211720d5c1ab0abd15163ba815b21e906ae2a485730a8a06aa2afd3250a8f151c90684171df9151e161841f1e1d151664196e08a8715240ad854700ca14743ba8575065e15cc1b1851b1af2169c2a1830f065e0a4c96e853d069a051a2a1c06502b612122a0c0c72076463c13891ae8a7f1dd487a453b824e0d0229cc33507be48aa281c50308223c1c1dd923288573b9c2089198885310ac19a84288a6f427428391988a6b05f418744bb89760192062d54f018914ce06e91a28a6313bcc14447588ea142428290b68a5b14b428485051f5514bea20825e8a5b3fd42838fac8a570e9c74045279f0a103c7c645259dfa0f7c78345239e320cd477e45158f520d02289c5131ff20fe47f94513874e103c7f8450b8a163fa419a8ff28a170f7c2078fea8a073c642078f0689f3056459a435f86be3e1c1ef8f7c86bf103c1af44f7b18661d49a444f589ca1e8497344f3856a04da26ecf070a0a3c8a269c4d3082e0b0c76c44d39dba107c8c244cb8cca043c2c7847f306d13262648edd08224642264c3f9082e3b6a263cee7083e463a261c8a9047d0f3610e929f079913062c79300897b00dc1f585b728b512e6087876289671e8c2fb823f25520fda258c4e11aae12b694f821c84b34dec12c442da4aa4934364925a85ef390428382f6878f10b41e344ab89761a3a254c1a700c9126e3dc87b709361bba08fc3a1023d129e91083df240d12969578aec86ef0ddc4f144a392021fea250c1791bad127e35586af1b4a5d3c671449b8dee4e3224cc80b0685125e0c481871825125601b81dc89272c449fe44858a9243d4a78876288fb294c5338e0514d511ee1c6846f94c229a49408a6a88db14247a243e9806e03dc1f4446988d20fe41ef920888d347fc161922481ef15cc07b4455a21e0f7c883444f8586) (q (ReplayFast.packedGroup 6 0x554280811112d20b2a088c655095202940bb82d52c1e005c11a828d02e2030c14d82d30972184c2c7859f0a9e15342a585b30dc201cc0cf81550a0206940d3819726ba0584aa78c1301620e1413f8e59301602dc17781cf02221c4c38781a3059e32120d3c2d32d22069c177c009039d069e16981a70e1e073a0d3c2ef0756069a0d2c1a500121c4c9cc870f0352311216ac0a502e20b5447d84b885df0bbc5e6832717410bbe18e831918010b560528177046a005c28085408597069c195912c8537178c95e428d899e19aa0c6c1710b1e06342cf41a5834a0e9c2274235814a163c01b85e5038716b42cf40a5802e163c05281c3051a0724165829b0ae6133c019847f046a4e4a14dd8372a760d94019837c851b163c37085710b6638da0e1c0a5002e163c0e186e1086a16cc2b8810f0cde1464a5f815902b614bc20d42358b1e003c1b2850f0745070e05280170b1e15c42cf810f0b661a0ca5f817f02b6159c75940a58b1e0c3c2d986e1033e055405297a1269655f2052c1550b1e0c3c2d9892d0dc2005c2a3862908920294aa780fd255e0ee207ec15b0ef6030a052c0b12801005e25481550b1e05f40bc8173002e195417780a5073a070c2ed86e10c22196406184b9257a4f7c07e954f01620a3405897a081fb030c2c7865901fa573437f834106fe0b5411a97a1051b500449641c382fa05cc17780a5002e163c18781c90bca0ff405a81c32b4a56dc14d41c382fa05cc17780a5061e179405a81c9073a005c32a8179033e12a40aa858f05e20cbc95781c3016257343498d4b1cd60a0432386490a62174cc1a83ef300609b413f83688387163caa7837f09aa070c14b851d2f06174c14642f182fa05cc17780a5061e179405a839d002e195425481550b1e0d040cb954f0b8602c41c286491cd60bc4061439d82fa05cc17780a5002e163c19b833d04fa030caac81ba85df005c0be82ef0ae20c3c2c785b3306d0bbe00b817d0b1e1b8436985710b660e742a340178b1e005c10ac5750b3d070e2c7983a802f067c254858f002e06540938337146a2aac23e41bb8f5612940e440178b1e065400b41a38376052c38981c2814b3f34b96401782fa163c00b863d05960c3cc1b85730345005ea53817302fa067c254846f061e07242f283fd016a1a2c3238017065e4abc05285730c3a0f74adb93ec814b1a441bf85e50d161924a29881507de5b4414680a51c9a0a1a00bc17d08de0c3c2f2868b0c92514ca5380b50d2205e40cf84a902aa194ca7385d307de600c00b821504620d0401082ee842b0854b6840178952005c1a0468380824a7233fc155051119f62c784ee8afb19f41fc857c8cfb46fc1ef91cc8cf719ec1fc82c3230519ee8c883df230919e633c83a7081e488a33cd22d07f248fa33bc5dd004e1eca233c46714b1023e5fa8bf10646051c5cd4065811e01920ffc1ff00c902be05780648a7314e4032416f82de01922b3c56700c9132e26580648ce32cd403244b9897201920d7c1af00c912ae25580648947128c03244f989f20192337c76300c903de07b806487d30fa4032466ba7460192260c4c100c913de27b806481430284032435d86ba0192067c0cf00c9054e0a980648ccb38040324663a5760192330cfbf00c919769a480648cb33334032410f821e01920eec1dd00c90e6e1cd80648187030c03242038406019232bccd100c90b1616280648cab1a3c03242b185620192163c2c700c9012e0258064832b0654032416d82da01920c1c18300c9034e06980648c9b4bf4032463596260192312ceeb00c9188e61280648c431fec032461da0fe0192308cdcb00c917eeabd80648bf3347c03245f5931201922f7c95900c9179e40980648bb3206c03245d3b18601922e6d8cb00c916d642380648b67344c03245afaa5e01922d6c90100c916a69d280648b4f1f6403245a5a58601922d1c8af00c9163e2c780648ae715cc03245918b2201922c9c59300c906860d08064833f067c03244b5896a0192257c4af00c9167e2d480648b37169c03245958b4a01922bac57500c915f616191bc8aef50d4a1882668ae31994032455f8bfa02522a1c0650ae651a2291c79900c90aee15d8bf8825704ac4c344f5a5e2501a02ec05d2651113603193b883a716540e9892c877f11341df44d7836607dc0f4908c892b327c6518cba890b07d487b441ba1ee106c66d446fa94e4f6220dc1e903ea3b121c9c6f30bcd0da61878d4b1d690d9e1d88e55061d0cc647b800d09bd0cb6a7992c526360722185c3bb23250bae7ed80dd23410b8e7d080dd206d096606e8fb303f23f5a04ac25907e9023e04a808f25850b3e42095f285331f141b3836906aa0cc46c582ce83ff135c3b141ab807e0b420d3d1c723ca09bc82440bf8532052c0a48d872732036c497401780ca069c9ae86bd00ca067c0a3858f199a0a1c8db81ff002e02fc23e41658d2a0594281817d02ee06aa0e9c2e30b2a24da0e7c2eb03a6073a164c3bb074e3b720f3cedf082e466a0dcd0f7235607dc8be41a5a4820cd4904415d865a31aa0a3c155028e01940d282c929d2056c83f8b350726245c3c192dd0372101c07a801302ba11ac01984c082bb245cc6183930b1e00cc1854147a6ba069416480fd29d2056c032819f0b1e069c0a3817d0ae205dc0f3851f0e9a1e0c0ae8d130c7a) (ReplayFast.packedGroup 6 0x1afc04781e920ed023e16981d105be07a40e788df2035015e000817102aa0174338827b011e015ca5b81f103d2443a02bc08f000205c40aa805d0ce209ec0ff81770882304c00b805703e242e202bc087088219bc2a4867104f6140402b82df03e2415c08993f5098620cc3d087f5245e00ac70580af0536443a047c17102aa000402e8671078a05f4199808f0157110425c409189ca1e742cb824c811f52dc0f690fa80bb00dc03184370109014631e89570cee511a023c7f510a6075a014c58f004b152c2cf4007841e396413493c501620a2425795af0cc100162c7859e800305c40be8177033e055428080070002051c9578005004a40f484f914100520b9ca7891c88053015c0898063010a00c47b7801b27ea20cc41b87f510ae02247f080cb29a2090c02391c4804b00140aa800700c6000404280310036051c957982d02ee05c40cf8501004a00a486e90731ea6015c08982df028a20cc41b87f510ae02247db80cb29a2090c88580478bfe075a014c001028e001c00292af03ee07a447d9150804b405c0f49028800b00040bb8335004a4194000800702ee051c0028025051a05f4254850109c600a4a7887b68053023c194831f1789009647d8006800b001c47d832a8003001c031817102fa05dc0cf81550a0210f4040843b002e0004002813f2082411423080251f4600a404880c7042e410c2e5846104564054b99888511aa011c8239297204d00a62d48f3501b624b2012d04520864104365805d01a216a479a892d14b2031c13983c2800b00040be91ca8003001c21d8017092e020421e817102ee067c25481550a020014014921307f6018c28087a3047e228c450882d106207dc0129109215e044c0f8915304be23ac16c921527ea0a9c27280010249009628087a3047e2284418843b0b8e009436286cb015607c48a740258a021e8c11f81f7114e23444508831087610340f885f30156437484391552266044cafc8fc72c32014418f814302421fc40128f5b04560242090c0b9130102ae031850104be0b64055961921624a5c84a40ab81563f44090918a815709046818fec8053413c82890530d961e8c2e381f1047e40a445388d1081a17cc8198d0320a90016003843b002e125c040843d07f6018c0bb8171033e0554280813f046a1e8c2e5823f11464ac40f881f7053e00141e8947520ba446c475902a800b14043d1823f114e23440f888a311a6000400280290156402c81584c305b2097a055c5cb0d96118420685b10be6199c10b80911e7a3cc494b8f32812302ac05880910cc10a7e280823f11464ac42e5905b205e40748068c6104be23ac79d82d920ce01742708fa507a2014400284c2846b05dc2808171087a020421d801720ca04fe271826f005a093445192b1105a0f442e285d70b9e431c14f911c800f05c40bb84a90a0204fc0408235088e12ec1a0834906d2138c137802d049a228c958882d07a217142eb80072172443c14fc29f2841001e01684e3049a228c95883d10bae17142d588a126da20b413783f7000e0164a0f9077053f0a7c0e64369a0ca14043d1823f11424db40f890590bee0fdc02a805920123e748038251050d0d2611a9213068204fc28087a3047e22849b6920302e214042fb83f700b242d21a0c235065705f40bb850123d2412c13791ca846b05c409f866f0a92163c222859e827f05c433784d50ab2152428f8177051a05f40cf84a90b1e051c96d82ef0c0e255c2cf8e3f0db204fc31680c529b243dc2c281e9084904fe33785490b1e147c4ab859f0c0e2c7431d80bb0bba272c554813e842b08d41d38214846b08d41fc82c323f508d611a920485df0bbc1ef833524650c76007801301090c6618c83df066a415a18cd051081e4132178c2ef07be416412d923285df480c207921285973de43d18f9684fb0554262423587be487a10ac40f066a47e20d3c215034e5c940b984b8834f069c11a82cb2d3a09f216ad1751db607bc89a42cb846a08548388571002e163c2f394090a3e14640b9817102b213543a082d30c7a163c28c8449297e4c0c7f3829b8146352a11ac2150ae2005c2c78655046a167c08784b90a9614640b98c2d18520d24a874235842a069c2b8823504fa181c31d427d8b1e09f211ac65520e2163c3148b1d016a05cc0b88159089208d413ec10f0a3108d62c78511185a0b4ca5f80e7260508560b584b8834f056c25c41a592425baa0b0c939125224ec0b0893081cf15d40c49286802f163c10a84a9146a039c00b865503470e3423e4111871224fa073c19f13910386070858f032a29aa070c4a90ca603840738a350732163cc37887316b234ec2b784cf14c1039e0938a6c81c3049c0cf89d50b46067c329838f16b215bc2b889ca814b05544974017802e12a40aa858f0caa0b54370859f0aca044409387b90e0a029449d892930aa24f2052c0a502ee0b54b0780170dc204443dc8235051a19540b8858f07925fcc5e390710bc61c142cf85b302aa030c25c861304fa02c42b284a90ca629ac09383770f9a243c41480e11466615452f40e180e60dd407380e1035202dca498c128223163c16a859f0aca02940b880c32c1e05dc11a828d0caa005c0cf84a90ca60a6c16981111702270470a8a0882c30e346874111814a05dc16a960f002e195411a828d02e2030c14d82d30dc2))) (q (ReplayFast.packedGroup 6 0x78c13980b114d202fc0d4408fa6ba005c0478d2286d7015c25d830f0ae252fc31f80e51e5e3aca18ac5e90976235c9da86f7257a32bc32a878483533e6c3ce8f9683433e3c06d80df1d2905267ae8e8303e63e52096c4b50292176206ac1a903be04a424889c901aa0c5453581a1025a28d218ac1a1146a0e3c52985930c2229842b6986f16b2615468788730ca61c145349269171e18cc3a6968d0dcd077e094892f095203545298a35025a077c535412d813604b42558a69124222f4531412994ce24bc24e8a52813f1b1c3f1408d895200dc0be808d04f61afc3dc408d82fa05dc0aa8129047e0dac3328a630b66154c087803702e20f8466e865d0e4658b41d883b3011a1edc3138c5f01222f52046c177021e197439185b319ba05543328a630b2615d4310874d0f4e144c04f83f715460c5404643f7813605544d8815f062a12342cc409f8b2605544948aad062a027a1b5c15506d605c402b93cf14c50f9e26886f70cb904a601b860109be0fac399812887bb487c28390c0875734dc75c43a39dba07e48cd439da18a106486641a9987e06a44d24389aeda09cc136838505f90e0630292e086ef3a9419a8eaa86eb115c22c85c3080200621a0c58f0af10cce1448e51050d03b61d28dcc809b01340768f1a8227597c27b40ed882248d2048c6db00b201d6062827e809b011c20f8f1a808f0d041bb92dd066603b48b1804d00ea383c76791a7296e38bc5a7813d0ba641847c9840329b62f9ca3c88670be2431c7ff809124b20b9c0898089008d03b61998381068203b472f98b3109e00341ba985886670d04907860906ee4b748a98381066612d431c85e103d64422013c58f0792115cac880270b850cce199837687030d040768e5f03ba485a199c417240d0776811858f06660774007800d080e23cc2db83e709de0e6a076ce491c22177c07642039b9a080a1bbc3411df23c442ef860906ee19041f543778bbe32f472f98b3109e00341f68375898211ac2b8434187760d0477c43698bd247741f5800f001a408c479867c86830e9c7858cbd1cbe0d0492c80e381c60d241a7c61310ce0ccc203800d03b90d262ba846b0afd0d061d38f0b0c36397c96e83410b1e0ae4707434194c6536c2848eac866715ec99c432b86563c142078f16865710441dd923086170c1492183bb1e190c161d384171e2d0a9e1538417082248a2153cf0707f23c3a152d1af0d8a46da14fc29f08220c2a14fcedb081e3b7a14dcc950c69097e1d292b28483090428285072165090689290a8847f015ca404143894e118423281431ef508d65ed831f06520c945d88c3b16de0c4466087a718f107fe18e819f24e1073e09b8171039e17340ff86072bc107fe25488810aea167c2c781d797aa298a0e7c13f026d059e2ba8145890e154c2cf414387f2141c855413f8b6606bc2a9866301f703ec43541378702160a092c15510d20a22090c05f22920212078c1370182049409094b10c0a181c31e863502aa067c2548287051204fc2fa89ef26de0ec40788477294d03c60aa8289050e082430286070c160ba413680f11e4504fe10494b10c1618147369859296e003c00682e92b8d04de3038420824b181c208923c82430554090860b0c0e0b0c1fc841722b648047828037010a05f402f91d3062242f416f8a228243181c0aa922708220f7c786920b04f6123c2fa8a6300be11d2060c6070dca043c2918a630182048423a9227082205c478641218182055430386e5021e148c53186270dc2105416183f9082e4804782899d01e205c42d9953d0a5a067c43582730689030625486070dca043c2918a630c0a18d4313860b0182141491484171e0d0306531817d02e20c4417b81c7018102be0b882f68157163c9c7851101cd02468b18fff048a493a047c3a11aba14f409b40598b8636940b34057800205c40aa805d0ce202bc22081ff1826005c0638059011e015c33784d50aba156c13d851f02fa05dc04892db2d260c14a08820f2f7a0b4c055910f203244543d1834e815707dc82b922f054602aa063cd4b297e028c29c40af80b2023c02b800102e2055402e867104f6051ca5b92db0123437c0fb915880b3023c02b800102e2055402e867104f600dc0be81770a02024402c80af296e1afc169840f21c2459415184e516ed0166803902d00b212cc2074091811e05c40aa800100ba19bc26a855d0ab6147c338827b03fe00dc0be81770a02241403092db2d260c140428f5700320b64a08820f002e021cbde82d3018e1e8c2fb823f11424db41fb8059024207dc88d907d20f21b2c2e48090824307dc80240c78a02031c831901b0f42032e1528b7e818f031c83b911f00b2044c3d084c2818f0a8c00590c901571e842728b868017016408993f50056002a047c17102aa000402e80ab00ae00040b8815500ba19c413d817d028e4b6c8a1840f228d015e0b8815500020174338827b02fa015c04780af081e47a2057c17102aa000402e80aa811f015c301805b02e20554000805d0cde1524338827b03fe05dc2548501011e110460983f7002e224c41a92eb047e1e443d087a3018e0b7c9fa81e92072418c80d8e0b027a02ba063c44100ba19bc2a4867104f6147c8648e0b0bd202bc95e80a309560a2484c408f80ae00040b8815500ba19c413d803702fa05dc0a3840f296e) (q (ReplayFast.packedGroup 6 0x72418788f910ce51e481194db0f5e1edc37386811aca0ce403ac417060a0e9c2848eaa80830ce4020834a801300ec004817d00ea23e4c59830f28f2408c37386811a962bb203ac00902fa0a9a004c4a9001101ae0e4817105da0e9c23a403d8a4e0fe41d38f86801300ec03a819b00ea04dc0bb857d042a00f43058008807b01d409b817100d600ec531803d0586090201ec06b007a01d410a8167026e05dc0b8857d0076298c303863b0bb6050c11a407580ea01ac04783a707f248ca047c08f02aa00dc042805f00ea00ec53193dd16f203045ea408f80ea07249ee80c1099101d60aa803b11f24f7c02e8eb3296e0ec409994db02fd01ae035807527be055402e803b11f2101420194db001a16dc0bf83ed026613ac2a1915e80eb01ac01d8a6300ea4f74303847502e20a9a03ac03b14c607240b893ce80d700ec531819b042a04dc2be817102ee11d430380098c761774076972509f611a4004832916ad00f6047806b02aa01d410a819f2e16144c01893ef007a0314c4a80f7068a09cc37840f78076105453140cf93622ab2062c1550109023e03a803100d605540479859039e01d401881550189023e03a803102aa023c062c0ad0109023e03a803d007617e4062808f02ee01ea062c06b02aa120c0e7408f80ea05c4035803d011e00ec0eb408f81824f742e6407b87ce13f203ac06b054d00f6035803d00ea03ec153403d82aa02b4afe8137007a072203ac06b035e0234153406b807601ac0aa909a80d700ec0358155015a1012035c681007651e4c5986e68077163c2d9806b007601d401d80cf014a023c01983c300f5023e0678571033e01ac01d92fb011e05542c787c11ad202ec09688010fda031461381dd06ae0d3417a867102e6628203dc03b02aa033c0588571099e01ec035808f028e163c2ec80c502224edc1608173059501ee047815500f6033c0a580fc819f15cc2b884cf00d600ec97d808f028e05542c782db019e19741cd816b0b6e146c9db84e7080e0d3c05683531a59033e2c784cf0ae60b6c2b892fb156e17a407b9473001e34b41a9835523ea0da41a882b7019d03f603d8571033e023c0aa80b10bb2031407e812f01762742097c06b00762adc267808f028e163c097811109ce05cc148412f899e00ec0358ab701ee0034007858f276e51b40b988f3052233ec27740fd80d600ec55b84cf011e051c2c7842301fa0444a368cfb06d1044655b80f7001e5e0c2de86130c0e11742778ce5081e33aa07ec06b011e35a417a8c26818b12a4267857300d600ec047814702aa163c32e839b29d606440b585bb0b6e1ba49db878701ca09fa05fc057061d023e01d8665011e15cc64384cf00ae031405f828d1a8e0efc09892dd0a863aca062c09b0cca163c31682c10e320e6a05fc03b0cca023c06292fb0b1e02fc203877126ce4eda062c4cf0b1e003466980f709420faa05fc08f00ae00ec0a386710bde13e40b981e51d65023e332807b807601ac03ac601264a140c01d86651f8201ae01d806b00ae0f4a035c05700d600ec37284c680d700ec02b854680b3258c4b7831b12c9010606d80dd0a55009631386e5004a024201dc58f097600ec02b81730ae216cc06180410c6611443ba8074808312a451a84bb0caa067c01d85710082039402c831708f5016618b89cb13a627541c7928113a1010601d8041097605e42b88317033e055402c89cb01a212ec32a80050aca0d0c43a927300d6237465f815e80d73e9c272968113a5016601d84bb0ae20c5c32a80050aca0e34213404182aa010409384a9097615c432a819f26ba0162020c4a9097600ec2b88317033e055432a806b066e24f4494838f00824eec4e5404187320102035c03b02e6015c25d806b0cca18cc22880c300eb52fc0dd406b8976055432a84a9033e0166498816100b100ee2c785b3007501664a3894102222512020c939072a24c201dc4bb0082015c05f844907fa0164035862f02aa005c254803b000a152c1dc80e50db609fc7158e46807712ec02b80bf08920ff402c806b007601d41dc82731e5901d625d804100ae02fc22483fd00b201ac01d819f02aa12a41d686290c5e12ec00283b90a96153c36d827f018a06c46a982210452507202cc4bb00ae02fc22483fd09520104314862f02aa005c00280fd0a9601640f183b90db601d201dc4bb00ae02fc22483fd008218cc314862f0caa005c2c7803b05a206ac097807b032e00142a5805903c606c203dc4bb011d00ee0aa819f0976015c05f980308920ff425480410c66005c0ad851700d601ec01d81b080f7061c496807b035306a4194831f12f506a64c2832312dd061e11b8f2715521b6c61381c717de077ca30410785d63b8a05fc0410c5e12ec2b8805707de52fc006836502b6023e03581b08083015c25d858f03920c3c020817f02b6143c05f808f008637cc75940bf8976072428b850f061e19542c785e90bda0f6cb72810705a600246f98ebe811f163c25d81c2808312ec02b830f011e043c020408f8cca2e9cb72404180ae12ec187804102d607241fe972d002e163c047857507ae02d407380192702061c240839f06ce01ac759408f82d6163c28e805709760c3c2b883150e9a0104b9683ef0b720dac9ae808f017e1b0412984bb002e1bc205fd35d00ae12ec0e483fd2e5a067c0aa80170dd6) (ReplayFast.packedGroup 6 0x52e0a590f703ea07dc76f414ba1ee5da476b4137889204da05fc2e31d2d021630d808502864f6c05f4143a55e35b4a18413f8b7e102a097c4af061d021601580851dce07ec8c040f780564e2a042c0850056186c14f81c9095e0efc0b98671297e08e205fc02b1dcd0216015861b077e02141d881c90b6a17b453180bf27063b6c0b981f317aa040489a40bf8056186c1df81c9010a16d41d885ed14c602fc0f981fb14c600ac283850501ee04045ea817322fd040609983e7288218540bf85c3067a0cbcb9040f78056420c89c40bf8056141c2828ea31dca05cca209138810b298c30d802b21ee3ad40fc8edb0a0e141475194411dc900ae0738491005603dc042800d010202fc202842881ef055402e817100ae064a042c0e7092200ac016802b02aa0214031842881cf039c0be802b02ee03dc097843b02e2015c53183b502e205dc073817d005603dc097843b00ae298c639815d04e2464c283909881ef039c220843702e2015c25b8a6281cf00ac02b8a632902039c8c9850702e24262073c0572902103c8cc402b828600ac073814b027d039e280948d001205c45ea810d096d00ae280948d088a00ac0b884b6805705c422180f7088a1404a46817717aa00ac31885db27fa04042ea859102be383407383ca82bf055400481288057057425b8bd50c0e055400486370f2204a4271845f0aea173432c8553090e012487b802b079905768c185072129052e2488009028f110c046863c8287015c531413f892223ec33d40f782ee40cc161843d02ee015c531817118e500b6187844702fa05dc02b802d206240e40f89431204900b6187817d02ee015c016814701ed00b6187817d02ee04bc2238057027e461c01684e30286051e97c91ac82870f3410e846108c6228c8d38f67256201241e885d721ed04fe02b827103e250c4899412fa30a466c8bb8271206d03de8b9917904b640c2055c0f70262163c055412d8ad2142478b827722cd04460be8310821b11145d440fd8416083c14140fb8b765cc207bc58f051a0f8c055c0ab021903b6004833d0c7903962578441174e05fa067c6bd068a05747498fe503de3f2a04cc00904f9014602b849102aa0144067816f020a149418b942307824bdc96e9267055a582c104826d05d2026451a8155093224ba067c057019e01461e987ad00a20356a528524819f0f4c0be8104817b11fc1f740a1843e4a7c1e8409b81361414236409b9e92141c7c4403b81ae033c0af4009801202f431984bb0076026c22892f92fd1026e05e809b067a0ec400484bb02fa599c19b92af0c662bb204dc009017a18cc04d84a9097600ecb7287b7276217a424d80e52cce4a4c24b84a30b5a167c2a9855501660284681969304964d8c9f186e704e63474a568384816717a42d69113085e386c24594ac814302f400484bb2dca17a431980e52526128cb33817100e6126c3db874d276203540cf84a90166029406b803b014203b4068808b019e26dc0d940cf81ae033c55140ed8e9a035400480bd0c66026c0cf84a90166029425d803b04e6369437395bf0f1e242c1d0826d016e278c07689c7118a2712076c0ed136229b2076ca41072e0b3a050c0bd001212ecb7285e90c66039494984a32cce05c424d87b70e9a0354087809b033e12a405980a501ae0f543c99821182603b40508a351362086c0d940ed851e09fa072c0bd001218ccb7287b7007650c421b86132656102c0bf8015136a3aca06ac0bd013629aa05ec0d5001202f425d85e714d5035606580b301aa002405e85910c220394052837114d200bc29489fa81ab002405e85910c2203940cf89cb0b46274465f8913101a22944df40bd817a032e2548a34818312a451e40bd816629b453482ab2a9902ee1b88a86816700ec531408f82e206ca012c3b115d9002601d8a63082a02ec0048025096a023c26f800f02aa4c940cf800d019a1b946ef92fb002226740c8803b3166268405984a9017a05a438e83370836510406040bd82fe1eac5ea40bb8012009425a808f09be003c0aa819f001a033437292fb0dbe52c411d899d007662cc05d94491fa502ee20883c31cf5023e012803b001262cc3728586804b00ec00484b5004a520481183d2804b00ec5318503004a05dc20a82f0804b023c28180250076002425a803725f60fac2f4810102e205dc0be819d012e0f1c16980cb05ed023e0cf808f004a002421486dd0b222c4425480bb0a0605f4554859c811f002405d8591033e140c01284b5007600dc97d83eb0bd205c40bb817d011e1b742498634811f0b4c63990f7037202f41548a9a804b00ec012808f0f6e219c281408f804a023c1e9409186ee0eec2b4408f866e0cf419f80250076002453184b525f6408c04787af01aa0fac2db8b6901ca078404840d58f5e4bec00693d7012302441a383aa8123103c283841102e63aaa047d0230a2a17a41f5819f22920bb420782ed06560eec2848ea6804b05f400484b50f72009401b9528804b00eca40879102ee0bc2004c03b0012023c046817d004a085418987b6804b00240478155011a00eca46813f0c5a05c42548a6301da1b6c01285c1053603549e740258dc218b431380910aa60092076c009011e023401d948d0cf5023e01d808f31660a9a060c62d0c4e0de404d95d10606127c485838904d1023e004803b14c6)))) (q (q (ReplayFast.packedGroup 6 0x1daa01ec1b3011e014a016c029005a015c0be8a63007a02240b881b3011f07dc0f8902121bd0226016817d00ae298c047802d02fa015c531817100a7014c26b81e90a0e4562029d10f0a0e41da01ec029005a00ac01e8029095e111c1eb802d0952002402b8a6302fa0a1c33f82510216022c30a805303ee02ba029c05714c605c4176403d805200b40bb817d0012015c0aa84a908be00f449b841d00a601840628011003600dc1af859d042a0c6422a84910546039c143867f033e4a5c12882171b46142c044809d103220743f8884d037a0a842e290ad0b86076c9a640538012055401e8937083a12a40198029005a015c531817d0b420a1c33f805302e206cc05383dd011a0d8c08f81a8814f00a4016817d00a6055401b81712c5a1684004803d126e10742ca80ea80a7167406081f703e2437c1f290dc807b0554014802d063a015c5318171033e49c401e84910b2a014c20e82ed01ce029c075c4a9001219fc4348155005200b402b8a63038a0bb40bb817d0aea06cc06095c108d637246e182e906a633041998be10c1a1ee43c540c188aa07a48ac83df22a1029e2548009050e055402b817700c2340c30a8f570bf61e143c882f0807b05f40aa8215007a144c045803701b6526c8a24053805a05f47038155005a05dc0be80611eae1674029832905e1014e254800917d100b60e484af0a0500a6075802d0c2e030402e802900a600240538aec81d712a401480c107ae01740298009014e00b425785750b86042c22b812d0256122a060c02900a6169405fc5530cb1029e30484350b4a16a422b948927b1014e0048155005212bc053802d00a612a4060830f090611cc1eb83d507e619fc0a58575025a0d74a18806f0c2e4abcaf28af9264254e475e80eb02f20b941e797c121ee0e8c05f810713c660344b3410784b2059c1b940bf926e285405f82a9020d04b633f8eb4818319fc0be805728621682053c4a9005210d43048053005a12bc2ba80a70b864984336867f018204ae00b9430818323ecb6940a7895e176c21a85cc80a700a42578053014e182434385cc81530a1c1d48332814f014c05180a7015200b401484af0182018c00c8009095205f40bb8057033e50c422697450b420ccc11983571c1a19a2060c053025e00a203fc49516a636440f58db080a701740168029086a15d425780a901460f5c23984710b1e5cb41fe80b5265d00b6060802d027a00a403f805d00a64f82016c0c11a9600a41eb84af02160ffc016410b8aea170c3438222805b0304014807f005a2d3c1d883d900ba014c257833d02e6042c21793e0821712a42ba8fe7289e10c400c40c1805212bc03f8535005901de2ba807680ff12bc2ba8609086a17842e1807788ae49840248662805b055401484af00ee018c21b803500ae102c2db81cb00ea00b203bc4a9003a00a42578575061e014c1ea83d707b20ec46a588452272386caaf837f04423f9ca27953d0916517c22985c30c1e184c1fd83ff14c64c0cc0e9543070e00241438dbb24fa62dc12a982102720ac403b893706b202ec095894080ef08dc03b80bb018206042c5807f1c26133415d40c1953e1d8455840bb863e02441db887324da384c4e1409186e228b203bc1a1029101d6116822b0b5101462e18da3039500a60aa8029305a01d2014c0210052014402b8075804200a41e94051a5ba520443394db14c602440968509066a0eec77d402980424b74c5988fb0c12163c03a85e10052002431e96d30012014203ac5b30c7100a601080292c161732020c0090c7900a647d84d280430084c59858f02c100860aa80770042183c0c3804100ea02ec2ba848b005251e205dc05d006651ec96e8daf28f2163c2ba810f0ac501d62f694b71c363b42020d455001a51e42c7805d25ba01042da82b9108a4cf45a785d2808311e415f846b00125154036800d28f2017496e8daf1d660d24260942307820fb46e1890906fe2efc29d402180ee017496e8021008201d443394db14c604b41dd827903da06dc7604075a5ba01746d78eb308f211dc235800928460ba41e083331b8637942db835509820fb40cf9802808300842358077003a16d42f680430762072c6d185c30c2601042c784c119a656da020c4a917ce002496e8287066615acc5b8e4d06b61654531907508d613c4277983d062e27bc0ce8a89018202ec9648bc0804301dc2ba8021008217b470d8047aa7a167a020c02100ba4b7419c8033074e105c789819700ba0f14023864325ba0ce43638417074e3b342ff8ebb0ba23acc6d7858f02e601d4286861309020b5c020819080eb0ce41d385690b1e105c766830b276e14741738fe7207e23d475f402180ba4b7421783390ca600849f783a7082e32ec085815d17ce219c02080751265057620b805d074e32ec265410b86fa536a03bc05d00ee11dc0ae407780ba4b74085819306f601dc76e8eb525ba017489c8043296e4cf45a785d3032f219ca6d807514c5064e0c9805d078a011c96e9139001252cc0cb85b50086072c99e8b4f175e058c32e85d30aa22f9ca6d888d03320a94102419780ba4b7475a4193a5ba01740c9410ba5ba017408581938bda3ad20c8c009126d042ea2a800d002a51e42c792dd00ba042c1f68375052a4c020c3c5e50501059e3658ee082c316cc6ac415d8592079a02ec15500b9) (q (ReplayFast.packedGroup 6 0x3ac401c803f9afe07e40fd81f32102429c848909d00de0bca018c43b086642d421c90cd0f2e00c47588d7f008a07e40fd81f32102429c848909d007e0bca022d0cd00de00d60f990908063096c807402da7da4b32014c009266a4ea486890cf0d8a119a00ed25924aa1b1492d40178b1e1962002c029001205540168031095e067c0028447026e01dc2f094d92912125c0328da9008a01d49b88266800b00c4257802d003a00a42f680430762352c1bf80170212001408580350392015c0be817700fa125caa1983d008a3534023811f120a18343c48267017e02ca023cd4b07620dfc022801d24f200ac12b824f0c3101162548009050e00aa01ac031095e00b42f68d4b000a042c00b83b10086007422186070c1600d408f8293065e0c34a38835b00a100d6014800909520554016801d0bda010c6a5803107aa005c00284af02160ec431581a700b2182c3038605088600d419982631e4e070402291b4806b00a400484a902aa00c42578575033e00b42f6801d0086352c1ea8017000a042c1d8862b034e01641d68035085e011a02cca630c16181c302859121b202a41ad816317aa046405e4005802e00c40168d4b0762010c2f68575095e067c25480291c36089c02c802b039200141ad80510c420eb2028c4af001237dc19786bd00a2235c3058311029a055ca2b4005806212bc014802d0bda386c0048059005607241d880430c9a1af4002805105260cbc46b8b48800b016401884af065a00a401685ed1c360554004802b0392352c00b810907aa010c2ba819f000a1af49c7805114c6235c315817305aa033c0578505024614a47ee853312ed01660168d4b044e17b470d8017076215d401884af003a00a408f80592dfa5b5cb808269203e001202cc02d0bda386c01884af005200d401581c8806b0ea41ad802d003a0ec46a5811f002e04240218575006212bc0048029088600146d9938f04ce298c59984e90f220cf416a80af02f645fc0f7913c800b00145318b6317a9005e01883d5005a352c1d880430bda12bc0cf801d02aa00a49bc80d101e6082401a81c900ce005c06380cd25060164123805f04c2014446b8fcd03ad017e004826516660cf40bf84f3035a329202cc2090aea122c225856104aa0ad46ba965e802f00c4257802d1a9600d4014842f0d0e005c46b8e2314c500d60aa8575006212bc0cf802d00fa5c2c974848b085e00aa018c02d003a0554014803121b614941d88d4b033e4de406880f30a0652dc1d8819f0266055486d80090c7a03b472d811302fd00c60168155001200a40188035026e085402c881f02de18f4a6c8da704ce23846be4035806200b401494b70762352c83a8575033e00740aa84a90012167c2b8859119ba298c31e80710a2619e4035874d0f12047c01d81c0806300b400e8155005200c42f68043076252dc6a5847908d611dc099837f0b2a017c0388051006a05f440f817100f203d4277953e806b00d4281407982aa002402b881f182a18f4bc24071833e0554004816f0d7a140c09a805702fa207c0908a6309d20bdc14e81f105d9017e2548009058e08f4143901f0bf500d6004816f0c7a0d046d1829b13dd00c6016802900b200c401a8525033e0554254800900ae05f40bb881f0242298c133960f0cfe08ac32282ef2646043407882f7082614142848bb905c2422201ac029001205bc177403180520164016815509520024018816f077e00d40be8177018a01e402f886f0cfe444c43487b909f6059202cc4a900120a1c2c34031874200c41df881f0666099a018c5e128ee0ccc131402d801200b4018817d00b2182c038863d0cee18e2038c031005a01640ea819f02aa0184247860b02ee12a400484af01020194038867f0d0e515c706809280e300ac018405980620164015406580ca49c202cc031005a00a402c84af02aa07fc00484af02de0434254828702aa015c531817d033e0ccc1d08121012e0bdc0f4829c80b3002404480710c0e051c0cf84a9001219fc143815500ae298c0bb817d011608cc118866308b249c40b88e4d0a5a044423a82f701360b3406d80588117067c25480090cfe0a1c0bb81551c1a1224b8580a3039e05c4726811d182501c625480090cfe01c42e186870bbe1732044c1550d1a03a42e640718b7216f422b8da30cea3ea40748660806300b40aa84a9001200a42ba8031033e04dc2ef808907b2196400285550aae1644531809d0c56522405387ab0f1e022c20d82870cfe0e846ae8da3021603cc9e295f9022e01c2045c7ab2882022c87b83b503ea3b6c2838ea2814f00b4044802900620274a448575000a298c053808b1c4502be76d85051dc9029e01480310aea00140478a62813b15d40028a63026e177c00486372d9a181c047c4dd036205cc04b81eb0539022e2548009050e19fc1298da2811300a41538031805a00a401884af0a4900c600484af175200c428f8a630bbe18e430596d301e2014e28284be806305cc25780090bbe18e4305847708d611e431e8155095215d464e841b024a19fc2ca816b1b8604146e4835517c100b6014802d0062072423c83be806305c40aa805714c605f401680310052067cb85803d00c20314257844701160f5c241805305ee1854b49890b0b86513494b802a80a70184254800900ae298c01481f700560bb433f92970c2a) (ReplayFast.packedGroup 6 0x2342228093001e377c665929903ea349c1238d98801f01440aa8009014a0ebc53180990c5618c405a84390096021400780113006452404b874d0f4e556c3b99441060e158cad493a90c9e0ccc13683bd00763f7a04bc05102aa002453180b50f66388ca21805b0512117402381832b0d023600191d50a0a47da042c00902aa029404983af14c602643158631016a111421c8085029a0064046809700b60a2407e8047030606c417e830927e208c411784dd1f3259ac1928b810cb62dba04bd181012b1214773408da026354c1bf80472a7e016c3d38e22810b02940048155075e298c09c80990c5611140258aab02d20214bce9675011a59aa049c0a5001205541d78a63027202643158445009602b4b2f81572cea59ac555808d8512060c05d408b875e017c7b64089815601c2042c155262101ee0048a851c0a2a2a03ccabf2e7e315a03bc0090c961ada03ac071265601b4a2a8634806f00dc281407380a21962038c0510cb2000202cc39900b101be1d282028017141c005406b8962107a034c4470429019e21a833080cb00240b7406380125842030c6f909d9017e004867e80bb21a4069405b80120a1a02cc7bd05150156028855b01fe02d2028c4a900a2164c4e440518012299c052805500a25a3c4fc40558b2229b2028c59100a229b2029c507246d014651a858f14c659241cc858114460144439926d24d2394c0c795631a4a02dc09c86970e9a4a34a18804c80a31554c2481a506da047c507404f8012299a010c15500424f3a026c0170a0e12fa024c9c7146600240d140478532047a022c3a52fed010e9748562804b0cdc0be833d061e07249578024807f02148d7403982aa034201bc171000100d60b9800080630354000402982aa008602b8a63000210ec0318437087a0024010800125f204a426c4021827e0012000c0210052000411f82ee8003008447d8031001200a4010800114c604340148053084100c60148021002e00c410a8063001206340bb817d021e19ac531831308121edc20984150a1210b463f4031804223ec0aa8029004200240c68a63279e074c2ba81cf028900a60aa8021002e00a40bb808d021e015c1f48a630aea167ca4085910a0e00c425f807b04f500c691483a7246500a60108037001205dc0be8f5700c200a4703899d2aae0012014c5b525f617b41d88005052e1cacc1e40218042009e1538547006a009c92284171e31009e1dd83a71e1d008601380210a0600a41e9803301c500a666583bb1cad008601383d3002e00e42848a630b1e147c28e93b709aa16d473680c9009a00a401091dc805300e428483d3033a00a401840399e460eec92a403180620eec7908ec31d3a380c1244031a4a6448c7cb906504320922014c0212671009e01383f10a4a002400b850714c618f428f86710f560b72013c009004e00c44ab851e804f009c00692f0804f009c004863d30b2002400b80290ce200c65318ba9097d00a626f85df0b5a616423b846b2962186c004849102aa00cc93386a731660b142c782c1099e13043a380030eea06146938dbf11860b7c49b869712fe238c49f40278012055426280090a4a18f4c59858f0792001200bcd811afe005c8628009005212bc01c90cd006242fc30492f10c7a23ecc59800d1d62163c0139301083e616485a4031802e431401484af00621044758403187e200e48668017218a00c471f909c8073005c8628029095e0cd420783bb216a42fc02e8eb08053010c80780291d6200e48668017218a00fc22090b504e205f48534043805205dc75840298072433400b90c500e600a41df8031008a42042da85ed008619c40f981cd02024242022c03903f2433201fc039219a0cd420783bb216a42fc25e8eb08073005c862800902aa00e422284c480733ac400b90c5001205542628017218a10fc85a8439001200c4303948b21aa355c27084b1110e1e443d092eb01f618dc853824d0bc21404840878b03d60be48484031a17e435c28f850514c5005e004801702aa04a200bc01700620fe485f40318062005c01c90b5092200d642798b3001a15c4c2c4031802e0e9c866401788be00e485a801707aa19642c88593008a433401880351d62148485f85f7007e3ebc07789330a0a250c6c389a4807f015404a4035807242d402290cd07b21244039803f039100c68668491008e43440188eb1006a0722018c039216a148485f80491f5e036c02a8f4b04d64ecc018404981ae57e484e4047a19a01247d78047213901263648039216a037475882010a42227417d90be808f43343648039216a50ec1289091008e3ac429090bf00b609aa023c1f32199011601c90b507aa117c13d84351d6242fc027804521a2157c06e80df213a3ebc7a582471ade42040f59090808b19642c88009122a001201cc2c302aa0114758815f002e00e41e284910cb204dc2e69439060216441ae8ca7070242447d790d1048a03744ae81eb0aee557c840404582be15d422f8039078a124421e86590b9a42fc2a985910b26121c1c08065009243447d790810bfa0154b9993c307e900e6248839d02be005c1e293310b7e001201ac0dd00d23eba018c6cb219d00a675883bb0b3610cc85a80350a0200a47a5803904de403a014c0351b0235fc01890d727da3ac421990b5095e00a4007803e806b3ac4a1880348073))) (q (ReplayFast.packedGroup 6 0x26000802b0aea002431885ad06ca002c21a84b88017298c0338063009900260158575016600941b298970f71001e001802b0aea043c05980cb009e05cc0b88007297e00242a2809d0361002601585750166009c09c8a63001251743db8613287d00260158575016652fc0138051009600248ef95451e1d001e0018006801315942ba80771b4235ec1db887324da49a4709807915822d642c4809e800f05c4013844900da05ac015857502be565c787905f241a1404070801f09c6491c2e780a08007032c00184af00e205c40038031095e0ebc0388171000e529421580350cee05ac019859b08f211dc2358065001a00243d986070126368ca26821100590026235847708f212bc01a8677012a0fb42da80a90016182c02f82e90011002e33b806f001500360c493f3011d002e03f80970b862f1ca264007806a00dca1787b68007032c1d78099000610cc21f84410016003402d8253001e1edc0b98006801f003c3dc833d0449003e3d48eb6801b10fc01f400b8132000c21f803f0132000c220843f0866032c027800b001a298c00787b90f6e0394a208eb6801f05cc19e801707620184029838b0d8a07e4894400d8196013c001800b0132110421f84331ada00340b9833d0a3e0ec43b882252906079404d801107160cec0fc80451eb10036220843f0f721edc07285e904ea053c0ac821326060972005c099088210fc219859b0bca32a40058055001a1ee43db839301ca191c0ac85110036023c021400d875e35b40b9833d0cde017c02d855d027608c412782248017026421983af14c6002c0b98337009a017c02d87a90bf616bc05580bb0f1d002e04c8441087e1ee43db93b101ca3adc18493970bf64d8a001c09901960ebc0278003001e00745318023007e00341df817102ee05f4040801700b60184009805300160054128822d1c0d004e1d7805b0f72298c1298013015a011c889803c80271ee4874816c8017000c00e8a63001a0efc0b8801700c205dc027803f00a6005465480cb075e013c04c8003001e0074011803f001a0efc0bb8a6302e2005c0298061002a08c4116805b041205f424b800b0ab2156c9778c130236093c703400b8196013c1d78003003a00fc04c800f004600341df817714c605c400b805300c20054116805b0bf605f43dc93b1092e020403e80130032021c72c800b1c0d0186283923280170efc30a936311d638ec16c8015246641940059122802b1b14834825b242d004e08e8c0b26c63932006c0cb009e0ebc001801d007e026400780230b364b3421d932b09fe184ca188013002a003404d808f0306016c0308179066e0cf43d484fb2ab602fc2fd80090f1e2da41a680bb039a028a030c0130f7205fc03080bd017f4cd415f8042817b17ec72696d528cd00260048155066502ee00494e480a301440ca40a58786029205cc00908f902de0a080a4816b01441e440b380a2195a017c02f014902c669e80a4815f597405240ad801213a2055c009294d02a60aa9802814f002487e40a3801205546e1409d80a237ca04dc1550159025e0288be0812b0144277409380a24dca048d66b0149023e69380a4811b5a3c052408580a234ea03fc05126c901ee05c80a480ef1274052404581b20292021c0510ac500b60048155050900ae028859e8047055405280b100be00acb3a84ff077d00760018057077e050c75b800902aa0294065804f000600fc02b83bf028602641fe800f0a1a049c0a8859b0f52008ca118aed00fe08b4115802d003601dc008838b1f3207cc8b64011814a3c6480080d91f2d003e0288099075e1edc3d7817902e605f419e83bf0286003c1468151079200440c1804500be03da008c7490bd62bb2007c15500121edc0b98017067a05f43d78a6306c2508c007860f15da08b4284801c801f102c006911315d9000e04c8439001e000c003c51f009a298a001c051001e02643158631016a111421c804b0c36166c24880cb075e013c3d380030f56008c0bf80110ac64dcc00394110076017caae80948077060c18f8091056621e440486cf0da21a5c3298e2a800f1bf43d5817f022a012c318862b0f4e000c00880b5075e298caad878f0a6e04c4099805b293a0e840d882ff03b205549f8805b25aa4f24003401180a200240aa874d002e0ebc2ac8bc30a36298c29b805b0512060c01d8047002100ee555831f0122166403d8bb680230c942838b772406138491d400f80a2055400480990c5618c405a84450872012c2cd80cb075e013c0b9816b001e056c0ac828d2fae0794a4480110f4e000c28880230ac6116c323938f077a0ee40d88325063e0a240df83911695008e6658e1f00d639c200dc15500a24a64021401180120554028809908725f5ca4484450c5618c42cd80cb075e13d428c855d00220a240c18175036208340df8e1b045a0af407c865080233b9c8cc817b2375003e0aa80cb075e05ac0b980990c5618c405a84450872166c0278a63011a003c26d88e109f619ac3d3855d1c46016c008980304a2527404740118012055405280cb075e298c711828909ba006c7fb920301b208740118f8b114608cc95880112469006e531801b0a0a07d4897401b8012055405280cb075e0a2402d82091aa6386c114822d003645247cc82fd095a00440f791568023173c1e8400f82aa029404c843914c6) (q (ReplayFast.packedGroup 4 0x1f040448a6300e61052001ca6b0006001c002800d14da013c4f1808d00ba27e2003c38313c50016000804f000e0014531858b146a27e404680b114da0c843128a22800f00044f1800514c6001cb248a23146a020cc588a0e800f278c1c1862314d900160008a3513c60e341c180050c4629b42c68007055e288a003c00113c60e0c002862314da16341048243009e1efc041815b0742283c193951706da187cbb595772e2621cc43c807b0e9a1d443a78699010a5e24bcd88590a3e15740e88d9703fa01640da8206800b00041c1804f031627e401c808d14da4d7412f80af1446015c339868504660c840538c291c860242001c4a914d600145318001001228d4027836f136622f4017887914da27e440480030bf6001c5294005946a003c10b800514da179c0058103014a022a002c001009e26cc43c880910e6021426a9515000a197c529400f874a1244015400d8b4e29aa005c00300131e44000c19f0001001e34b80b6800701c40398171008201d4281400194d2000c00380010012002c228802900d1002e06583af009e000c0038009000200ac2a5861b009618ac005800d234a48348ef805f001e298c29f80b500765222007c02109b23c3c3d3806b249500362ba815e80170004318802b0aea01441d780630186298c26c80770091) (ReplayFast.packedGroup 0 0x67c4e4800100061f1c2548a35071a0dc405c98491a1e21cc530815314da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40115 : (runProg 6 (evenMask 217) (s40115,get4 s40115 0) p40115).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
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
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h44 h64 h76 h78 h80 h84 h103 h108 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4157 u14 14) u39 39) u78 78) u103 103)
  have u81 := (R (R (R (R Z4158 u14 14) u39 39) u78 78) u103 103)
  have u33 := (R (R (R (R Z4159 u14 14) u39 39) u78 78) u103 103)
  have u97 := (R (R (R (R Z4160 u14 14) u39 39) u78 78) u103 103)
  have u20 := (R (R (R (R (R Z5080 u14 14) u39 39) u78 78) u84 84) u103 103)
  have good : Claims4 f s40115 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3327,(R (R Z7162 u64 64) u128 128),(R u1 Z3 1)⟩,⟨(R u29 Z1044 29),(R (R Z5112 u14 14) u78 78),Z7739,(R u29 Z1044 29)⟩,⟨Z1811,Z5750,Z1811,Z1811⟩,⟨(R u49 Z2589 49),(R (R Z6530 u64 64) u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u76 Z182 76),Z3632,(R (R Z7319 u64 64) u128 128),(R u76 Z182 76)⟩,⟨(R Z1249 u84 84),(R (R Z5187 u14 14) u78 78),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z1968,Z5849,Z1968,Z1968⟩,⟨Z2776,Z6725,Z2776,Z2776⟩⟩,⟨⟨(R u80 Z393 80),Z3861,Z7520,(R u80 Z393 80)⟩,⟨Z1402,Z5466,Z1402,Z1402⟩,⟨Z2189,Z6108,Z2189,Z2189⟩,⟨(R u113 Z2939 113),Z6850,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4851 u39 39) u103 103),(R (R (R Z7642 u24 24) u64 64) u128 128),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1533 93),(R (R Z5630 u39 39) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2382,(R (R Z6292 u64 64) u128 128),Z2382,Z2382⟩,⟨Z3044,Z6997,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3382,Z7213,(R u1 Z38 1)⟩,⟨Z1122,(R (R Z5129 u14 14) u78 78),Z7771,Z1122⟩,⟨Z1830,Z5770,Z1830,Z1830⟩,⟨(R u20 Z2647 20),(R (R Z6568 u64 64) u128 128),(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z277,Z3725,Z7344,Z277⟩,⟨Z1316,Z5248,Z1316,Z1316⟩,⟨Z2048,Z5978,Z2048,Z2048⟩,⟨Z2805,Z6766,Z2805,Z2805⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R (R Z4753 u14 14) u78 78),Z7555,(R (R Z481 u12 12) u14 14)⟩,⟨Z1420,Z5526,Z1420,Z1420⟩,⟨(R Z2240 u108 108),Z6158,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2973,(R (R Z6882 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4880 u39 39) u103 103),(R Z7664 u24 24),(R u80 Z813 80)⟩,⟨(R u93 Z1590 93),Z5661,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u44 Z2446 44),Z6406,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨(R u44 Z3068 44),(R Z7041 u24 24),(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3464,Z7240,(R u65 Z70 65)⟩,⟨Z1147,(R (R Z5147 u14 14) u78 78),Z7805,Z1147⟩,⟨Z1857,Z5798,Z1857,Z1857⟩,⟨Z2681,Z6620,Z2681,Z2681⟩⟩,⟨⟨(R Z323 u39 39),Z3769,Z7371,(R Z323 u39 39)⟩,⟨Z1348,Z5284,Z1348,Z1348⟩,⟨(R Z2077 u103 103),Z6016,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R Z2839 u103 103),Z6804,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z531,Z4773,Z7578,Z531⟩,⟨(R Z1461 u84 84),(R (R Z5562 u39 39) u103 103),(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R u44 (R Z2268 u12 12) 44),Z6200,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z2993,Z6919,Z2993,Z2993⟩⟩,⟨⟨Z927,(R (R Z5060 u14 14) u78 78),Z7691,Z927⟩,⟨(R u80 Z1649 80),(R (R Z5684 u39 39) u103 103),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2515 113),(R (R Z6448 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7093,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3534,Z7278,(R u65 Z117 65)⟩,⟨Z1194,(R (R (R (R Z5165 u14 14) u39 39) u78 78) u103 103),Z1194,Z1194⟩,⟨Z1936,(R (R Z5823 u39 39) u103 103),Z1936,Z1936⟩,⟨Z2751,(R (R Z6688 u64 64) u128 128),Z2751,Z2751⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3825,Z7495,(R (R Z374 u16 16) u24 24)⟩,⟨Z1369,(R (R Z5423 u39 39) u103 103),Z1369,Z1369⟩,⟨(R u44 Z2150 44),Z6062,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2879,(R Z6824 u24 24),Z2879,Z2879⟩⟩,⟨⟨Z554,Z4824,(R (R Z7611 u64 64) u128 128),Z554⟩,⟨(R u93 Z1494 93),(R (R Z5609 u39 39) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2326 109),Z6250,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3018,(R Z6972 u24 24),Z3018,Z3018⟩⟩,⟨⟨(R (R Z984 u81 81) u84 84),(R (R Z5093 u14 14) u78 78),Z7718,(R (R Z984 u81 81) u84 84)⟩,⟨Z1755,Z5721,Z1755,Z1755⟩,⟨(R u113 Z2552 113),(R (R (R Z6491 u24 24) u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3234 u64 64),Z7118,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3335,(R Z7176 u24 24),(R u1 Z12 1)⟩,⟨(R u93 Z1070 93),(R (R Z5116 u14 14) u78 78),Z7745,(R u93 Z1070 93)⟩,⟨(R Z1815 u97 97),Z5754,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2604 113),Z6538,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3639,Z7323,(R u1 Z195 1)⟩,⟨(R Z1253 u84 84),(R (R Z5191 u14 14) u78 78),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z1973,Z5861,Z1973,Z1973⟩,⟨Z2780,Z6734,Z2780,Z2780⟩⟩,⟨⟨(R u80 Z397 80),Z3874,Z7526,(R u80 Z397 80)⟩,⟨Z1406,Z5489,Z1406,Z1406⟩,⟨(R u44 Z2199 44),(R Z6122 u24 24),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2950,Z6857,Z2950,Z2950⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4859,(R Z7647 u24 24),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1554 29),Z5636,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2394 45),Z6362,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3048,Z7007,Z3048,Z3048⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3395,Z7217,(R u1 Z42 1)⟩,⟨Z1132,(R (R Z5134 u14 14) u78 78),(R (R Z7775 u64 64) u128 128),Z1132⟩,⟨Z1834,Z5775,Z1834,Z1834⟩,⟨Z2660,Z6584,Z2660,Z2660⟩⟩,⟨⟨Z292,Z3732,Z7353,Z292⟩,⟨Z1327,Z5255,Z1327,Z1327⟩,⟨(R Z2052 u39 39),Z5986,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2815,Z6771,Z2815,Z2815⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4757 u14 14) u78 78),(R (R Z7560 u64 64) u128 128),(R u76 Z488 76)⟩,⟨(R u20 Z1431 20),(R (R Z5534 u39 39) u103 103),(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨(R u44 Z2245 44),(R (R Z6168 u64 64) u128 128),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z2979,Z6890,Z2979,Z2979⟩⟩,⟨⟨(R u80 Z823 80),Z4886,(R Z7674 u24 24),(R u80 Z823 80)⟩,⟨(R u93 Z1594 93),Z5666,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6414,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3082,Z7054,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3489,Z7245,(R u1 Z89 1)⟩,⟨(R Z1169 u24 24),(R (R Z5151 u14 14) u78 78),(R (R Z7814 u64 64) u128 128),(R Z1169 u24 24)⟩,⟨(R Z1866 u108 108),Z5803,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2714 113),Z6656,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z343,Z3793,Z7385,Z343⟩,⟨Z1352,(R (R Z5288 u39 39) u103 103),Z1352,Z1352⟩,⟨(R Z2081 u103 103),Z6024,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2846,Z6809,Z2846,Z2846⟩⟩,⟨⟨Z538,Z4799,Z7583,Z538⟩,⟨(R u29 Z1477 29),Z5588,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2314 109),Z6216,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2997,Z6930,Z2997,Z2997⟩⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R (R (R Z5065 u14 14) u39 39) u78 78) u103 103),Z7695,(R (R Z931 u81 81) u84 84)⟩,⟨Z1732,Z5700,Z1732,Z1732⟩,⟨(R u49 Z2524 49),(R Z6458 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3181 u64 64),Z7101,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3575,(R (R Z7286 u64 64) u128 128),(R u65 Z127 65)⟩,⟨Z1198,(R (R (R (R Z5169 u14 14) u39 39) u78 78) u103 103),Z1198,Z1198⟩,⟨Z1948,(R (R Z5828 u39 39) u103 103),Z1948,Z1948⟩,⟨Z2759,Z6696,Z2759,Z2759⟩⟩,⟨⟨Z380,Z3830,(R (R Z7500 u64 64) u128 128),Z380⟩,⟨Z1381,(R (R Z5435 u39 39) u103 103),Z1381,Z1381⟩,⟨Z2170,Z6070,Z2170,Z2170⟩,⟨(R Z2888 u128 128),Z6829,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z564,Z4831,(R (R Z7622 u64 64) u128 128),Z564⟩,⟨(R u93 Z1498 93),Z5614,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2331 45),Z6258,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3029,(R Z6979 u24 24),Z3029,Z3029⟩⟩,⟨⟨(R u20 Z991 20),(R (R Z5099 u14 14) u78 78),(R (R Z7722 u64 64) u128 128),(R u20 Z991 20)⟩,⟨(R Z1760 u97 97),(R (R Z5728 u39 39) u103 103),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2556 113),Z6498,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R Z3259 u128 128),Z7128,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3351,Z7202,(R u65 Z21 65)⟩,⟨(R u93 Z1083 93),(R (R Z5120 u14 14) u78 78),Z7756,(R u93 Z1083 93)⟩,⟨(R u44 Z1820 44),Z5759,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2614 113),Z6552,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3645,(R (R Z7331 u64 64) u128 128),(R u65 Z227 65)⟩,⟨(R u29 Z1261 29),Z5229,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2030,Z5958,Z2030,Z2030⟩,⟨Z2784,Z6742,Z2784,Z2784⟩⟩,⟨⟨Z406,Z3878,Z7534,Z406⟩,⟨Z1410,Z5497,Z1410,Z1410⟩,⟨Z2231,Z6132,Z2231,Z2231⟩,⟨Z2961,Z6869,Z2961,Z2961⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4868 u39 39) u103 103),(R Z7652 u24 24),(R Z748 u16 16)⟩,⟨(R u29 Z1565 29),Z5644,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2411 109),Z6380,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3052,(R (R Z7015 u64 64) u128 128),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3422,(R Z7227 u24 24),(R u65 Z62 65)⟩,⟨Z1136,(R (R Z5138 u14 14) u78 78),Z7785,Z1136⟩,⟨(R u44 Z1838 44),Z5786,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2668,Z6594,Z2668,Z2668⟩⟩,⟨⟨(R Z297 u78 78),Z3758,Z7358,(R Z297 u78 78)⟩,⟨Z1335,Z5267,Z1335,Z1335⟩,⟨Z2068,Z5994,Z2068,Z2068⟩,⟨Z2822,(R (R Z6778 u64 64) u128 128),Z2822,Z2822⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4761 u14 14) u78 78),(R Z7567 u24 24),(R u76 Z500 76)⟩,⟨Z1443,Z5542,Z1443,Z1443⟩,⟨(R u44 Z2253 44),Z6182,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z2985,Z6904,Z2985,Z2985⟩⟩,⟨⟨(R u20 Z895 20),Z4892,(R Z7678 u24 24),(R u20 Z895 20)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5672 u39 39) u103 103),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2495 49),Z6428,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3100 u128 128),Z7082,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3498,Z7251,(R u1 Z99 1)⟩,⟨Z1180,(R (R Z5156 u14 14) u78 78),Z7840,Z1180⟩,⟨(R Z1870 u108 108),Z5813,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2731,Z6664,Z2731,Z2731⟩⟩,⟨⟨(R Z350 u103 103),Z3799,(R (R Z7394 u64 64) u128 128),(R Z350 u103 103)⟩,⟨Z1356,Z5292,Z1356,Z1356⟩,⟨(R u109 Z2115 109),Z6032,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2866 u24 24) u64 64),Z6815,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u76 Z543 76),Z4807,Z7591,(R u76 Z543 76)⟩,⟨(R u93 Z1486 93),Z5598,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2318 109),Z6224,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3004,Z6948,Z3004,Z3004⟩⟩,⟨⟨Z936,(R (R Z5070 u14 14) u78 78),Z7702,Z936⟩,⟨(R Z1736 u33 33),(R (R Z5709 u39 39) u103 103),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u49 Z2529 49),(R Z6472 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3202,(R Z7108 u24 24),Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z139,Z3613,Z7309,Z139⟩,⟨Z1230,(R (R Z5174 u14 14) u78 78),Z1230,Z1230⟩,⟨Z1956,(R (R Z5836 u39 39) u103 103),Z1956,Z1956⟩,⟨Z2768,(R (R Z6706 u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨Z385,Z3848,(R Z7506 u24 24),Z385⟩,⟨Z1390,Z5444,Z1390,Z1390⟩,⟨Z2180,Z6086,Z2180,Z2180⟩,⟨(R Z2892 u128 128),Z6836,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4839,(R (R Z7632 u64 64) u128 128),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1504 29),Z5621,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2337 45),Z6272,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3033,Z6983,Z3033,Z3033⟩⟩,⟨⟨(R u20 Z998 20),(R (R Z5103 u14 14) u78 78),(R (R Z7729 u64 64) u128 128),(R u20 Z998 20)⟩,⟨Z1765,Z5732,Z1765,Z1765⟩,⟨Z2575,Z6510,Z2575,Z2575⟩,⟨Z3317,Z7137,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3372,Z7206,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1114,(R (R Z5125 u14 14) u78 78),(R (R Z7765 u64 64) u128 128),Z1114⟩,⟨Z1824,(R (R Z5765 u39 39) u103 103),Z1824,Z1824⟩,⟨Z2626,Z6560,Z2626,Z2626⟩⟩,⟨⟨Z247,Z3663,(R Z7337 u24 24),Z247⟩,⟨(R u93 Z1292 93),Z5240,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2044,Z5966,Z2044,Z2044⟩,⟨Z2789,Z6754,Z2789,Z2789⟩⟩,⟨⟨(R u65 Z447 65),Z3882,(R (R Z7538 u64 64) u128 128),(R u65 Z447 65)⟩,⟨Z1414,Z5521,Z1414,Z1414⟩,⟨(R Z2236 u108 108),Z6148,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2967,(R (R Z6873 u64 64) u128 128),Z2967,Z2967⟩⟩,⟨⟨Z776,(R (R Z4876 u39 39) u103 103),(R (R (R Z7659 u24 24) u64 64) u128 128),Z776⟩,⟨(R u29 Z1569 29),Z5653,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2424 109),(R (R Z6398 u64 64) u128 128),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3061,(R (R Z7030 u64 64) u128 128),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3430,(R Z7232 u24 24),(R u65 Z66 65)⟩,⟨Z1143,(R (R Z5142 u14 14) u78 78),Z7794,Z1143⟩,⟨Z1850,(R (R Z5792 u39 39) u103 103),Z1850,Z1850⟩,⟨(R Z2677 u84 84),Z6606,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z302,Z3763,Z7364,Z302⟩,⟨Z1343,Z5276,Z1343,Z1343⟩,⟨Z2072,Z6006,Z2072,Z2072⟩,⟨Z2835,Z6797,Z2835,Z2835⟩⟩,⟨⟨Z512,(R (R Z4765 u14 14) u78 78),(R Z7572 u24 24),Z512⟩,⟨(R u76 Z1451 76),(R (R Z5551 u39 39) u103 103),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6192,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z2989,Z6911,Z2989,Z2989⟩⟩,⟨⟨Z901,Z4901,(R (R (R Z7686 u24 24) u64 64) u128 128),Z901⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5680 u39 39) u103 103),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2507 113),Z6438,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3104 u108 108) u128 128),Z7086,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3512,(R (R Z7264 u64 64) u128 128),(R u1 Z103 1)⟩,⟨Z1184,(R (R Z5161 u14 14) u78 78),(R (R Z7848 u64 64) u128 128),Z1184⟩,⟨(R u109 Z1906 109),(R (R Z5819 u39 39) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2743,(R (R Z6672 u64 64) u128 128),Z2743,Z2743⟩⟩,⟨⟨Z354,Z3818,(R Z7489 u24 24),Z354⟩,⟨Z1360,Z5300,Z1360,Z1360⟩,⟨(R Z2133 u97 97),Z6052,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2872,(R Z6819 u24 24),Z2872,Z2872⟩⟩,⟨⟨(R u76 Z547 76),Z4813,Z7599,(R u76 Z547 76)⟩,⟨(R u93 Z1490 93),Z5603,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2322 109),Z6242,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3011,(R (R Z6958 u64 64) u128 128),Z3011,Z3011⟩⟩,⟨⟨Z979,(R (R Z5089 u14 14) u78 78),Z7707,Z979⟩,⟨Z1751,Z5714,Z1751,Z1751⟩,⟨Z2548,(R Z6484 u24 24),Z2548,Z2548⟩,⟨(R Z3208 u128 128),(R Z7113 u24 24),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3617,Z7315,(R Z163 u12 12)⟩,⟨Z1237,(R (R Z5179 u14 14) u78 78),Z1237,Z1237⟩,⟨Z1963,Z5842,Z1963,Z1963⟩,⟨Z2772,Z6715,Z2772,Z2772⟩⟩,⟨⟨Z389,Z3855,Z7512,Z389⟩,⟨Z1395,Z5452,Z1395,Z1395⟩,⟨(R Z2185 u108 108),Z6096,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u113 Z2927 113),Z6843,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4843,(R Z7637 u24 24),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1527 93),(R (R Z5626 u39 39) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2360 109),Z6284,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3038,(R (R Z6991 u64 64) u128 128),Z3038,Z3038⟩⟩,⟨⟨(R u20 Z1005 20),(R (R (R (R Z5107 u14 14) u39 39) u78 78) u103 103),Z7733,(R u20 Z1005 20)⟩,⟨(R (R Z1791 u33 33) u39 39),Z5737,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u49 Z2579 49),Z6520,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3323,Z7146,Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3328,(R (R Z7166 u64 64) u128 128),(R u1 Z4 1)⟩,⟨(R u29 Z1050 29),(R (R Z5113 u14 14) u78 78),(R (R Z7740 u64 64) u128 128),(R u29 Z1050 29)⟩,⟨(R (R Z1812 u97 97) u103 103),Z5751,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u49 Z2591 49),(R (R Z6532 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u76 Z185 76),Z3633,(R Z7320 u24 24),(R u76 Z185 76)⟩,⟨(R Z1250 u84 84),(R (R Z5188 u14 14) u78 78),(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨Z1969,Z5851,Z1969,Z1969⟩,⟨Z2777,Z6729,Z2777,Z2777⟩⟩,⟨⟨(R u80 Z394 80),Z3866,(R (R Z7521 u64 64) u128 128),(R u80 Z394 80)⟩,⟨Z1403,Z5472,Z1403,Z1403⟩,⟨(R u44 Z2192 44),Z6113,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z2942,Z6853,Z2942,Z2942⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4852,(R Z7643 u24 24),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1535 93),Z5633,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2383 45),Z6350,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3045,(R (R Z7000 u64 64) u128 128),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3384,(R (R Z7214 u64 64) u128 128),(R u1 Z39 1)⟩,⟨Z1124,(R (R (R (R Z5130 u14 14) u39 39) u78 78) u103 103),Z7772,Z1124⟩,⟨Z1831,Z5771,Z1831,Z1831⟩,⟨(R u20 Z2648 20),Z6572,(R u20 Z2648 20),(R u20 Z2648 20)⟩⟩,⟨⟨Z283,Z3726,Z7347,Z283⟩,⟨Z1321,(R (R Z5250 u39 39) u103 103),Z1321,Z1321⟩,⟨Z2049,Z5980,Z2049,Z2049⟩,⟨(R Z2810 u39 39),(R Z6767 u24 24),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),(R (R Z4754 u14 14) u78 78),(R (R Z7556 u64 64) u128 128),(R (R Z482 u12 12) u14 14)⟩,⟨(R u20 Z1422 20),Z5531,(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨Z2241,Z6160,Z2241,Z2241⟩,⟨Z2975,(R (R Z6883 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R Z4881 u39 39) u103 103),(R Z7665 u24 24),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u93 Z1591 93),Z5662,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6408,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u44 Z3072 44),Z7042,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3465,Z7242,(R u65 Z71 65)⟩,⟨Z1148,(R (R Z5148 u14 14) u78 78),Z7806,Z1148⟩,⟨Z1860,Z5799,Z1860,Z1860⟩,⟨(R u49 Z2682 49),Z6624,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z329,Z3773,Z7375,Z329⟩,⟨Z1349,(R (R Z5285 u39 39) u103 103),Z1349,Z1349⟩,⟨(R Z2078 u103 103),Z6018,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2840,(R (R Z6805 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4776 u39 39) u103 103),Z7579,(R Z534 u12 12)⟩,⟨(R u29 Z1468 29),(R (R Z5563 u39 39) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2303 45),Z6204,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2994,Z6921,Z2994,Z2994⟩⟩,⟨⟨Z928,(R (R Z5061 u14 14) u78 78),Z7692,Z928⟩,⟨(R Z1654 u128 128),Z5689,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z6450 u24 24),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7094 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3536,Z7280,(R u65 Z118 65)⟩,⟨Z1195,(R (R (R (R Z5166 u14 14) u39 39) u78 78) u103 103),Z1195,Z1195⟩,⟨Z1937,(R (R Z5824 u39 39) u103 103),Z1937,Z1937⟩,⟨Z2754,Z6690,Z2754,Z2754⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3826,Z7496,(R (R Z377 u16 16) u24 24)⟩,⟨Z1370,Z5432,Z1370,Z1370⟩,⟨(R u44 Z2151 44),Z6064,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2882,(R Z6826 u24 24),Z2882,Z2882⟩⟩,⟨⟨Z555,Z4826,Z7618,Z555⟩,⟨(R u93 Z1495 93),Z5610,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2328 109),Z6252,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3023,(R Z6973 u24 24),Z3023,Z3023⟩⟩,⟨⟨(R (R Z985 u81 81) u84 84),(R (R (R (R Z5094 u14 14) u39 39) u78 78) u103 103),Z7719,(R (R Z985 u81 81) u84 84)⟩,⟨Z1756,(R (R Z5725 u39 39) u103 103),Z1756,Z1756⟩,⟨(R u113 Z2553 113),(R (R (R Z6492 u24 24) u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3235 u64 64),Z7120,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3337,Z7180,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u93 Z1076 93),(R (R Z5117 u14 14) u78 78),Z7746,(R u93 Z1076 93)⟩,⟨(R (R Z1817 u97 97) u103 103),Z5755,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u113 Z2605 113),Z6540,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3641,Z7324,(R u1 Z201 1)⟩,⟨Z1254,(R (R Z5192 u14 14) u78 78),Z1254,Z1254⟩,⟨Z1974,Z5866,Z1974,Z1974⟩,⟨Z2781,Z6735,Z2781,Z2781⟩⟩,⟨⟨Z398,Z3875,Z7527,Z398⟩,⟨Z1407,Z5490,Z1407,Z1407⟩,⟨Z2209,(R Z6124 u24 24),Z2209,Z2209⟩,⟨Z2953,Z6858,Z2953,Z2953⟩⟩,⟨⟨Z724,(R (R Z4860 u39 39) u103 103),(R Z7648 u24 24),Z724⟩,⟨(R u29 Z1555 29),Z5637,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2395 45),Z6366,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3049,(R (R Z7008 u64 64) u128 128),Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3397,Z7219,(R u1 Z43 1)⟩,⟨Z1133,(R (R Z5135 u14 14) u78 78),Z7782,Z1133⟩,⟨(R u44 Z1835 44),Z5776,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2662,Z6586,Z2662,Z2662⟩⟩,⟨⟨(R Z294 u78 78),Z3735,Z7354,(R Z294 u78 78)⟩,⟨Z1328,Z5257,Z1328,Z1328⟩,⟨(R Z2053 u39 39),Z5988,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2817,Z6773,Z2817,Z2817⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4758 u14 14) u78 78),(R (R Z7563 u64 64) u128 128),(R u76 Z489 76)⟩,⟨(R Z1436 u12 12),Z5538,(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨(R u44 Z2247 44),Z6170,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z2982,Z6895,Z2982,Z2982⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4887,(R Z7675 u24 24),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u93 Z1595 93),Z5668,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2490 49),Z6416,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3087,Z7059,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3493,(R (R Z7247 u64 64) u128 128),(R u1 Z90 1)⟩,⟨Z1175,(R (R Z5153 u14 14) u78 78),(R (R Z7816 u64 64) u128 128),Z1175⟩,⟨Z1867,Z5809,Z1867,Z1867⟩,⟨(R u113 Z2719 113),Z6658,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z347,Z3794,Z7386,Z347⟩,⟨Z1353,(R (R Z5289 u39 39) u103 103),Z1353,Z1353⟩,⟨Z2082,(R (R Z6026 u64 64) u128 128),Z2082,Z2082⟩,⟨Z2852,Z6810,Z2852,Z2852⟩⟩,⟨⟨(R u76 Z539 76),Z4804,Z7585,(R u76 Z539 76)⟩,⟨(R u29 Z1483 29),Z5589,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2315 109),Z6218,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2998,(R (R Z6931 u64 64) u128 128),Z2998,Z2998⟩⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R (R Z5066 u14 14) u78 78),(R (R Z7696 u64 64) u128 128),(R (R Z932 u81 81) u84 84)⟩,⟨(R Z1733 u33 33),Z5702,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u49 Z2525 49),(R Z6460 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3182 u64 64),Z7103,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3585,(R (R Z7291 u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z1199,(R (R (R (R Z5170 u14 14) u39 39) u78 78) u103 103),Z1199,Z1199⟩,⟨Z1951,(R (R Z5832 u39 39) u103 103),Z1951,Z1951⟩,⟨Z2762,(R (R Z6698 u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨(R u80 Z381 80),Z3843,(R Z7501 u24 24),(R u80 Z381 80)⟩,⟨Z1382,Z5436,Z1382,Z1382⟩,⟨Z2171,Z6078,Z2171,Z2171⟩,⟨Z2889,Z6831,Z2889,Z2889⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4835,(R (R Z7626 u64 64) u128 128),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1499 93),Z5615,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2332 45),Z6260,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3030,(R Z6980 u24 24),Z3030,Z3030⟩⟩,⟨⟨(R u20 Z992 20),(R (R Z5100 u14 14) u78 78),Z7723,(R u20 Z992 20)⟩,⟨(R Z1761 u97 97),(R (R Z5729 u39 39) u103 103),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2557 113),Z6500,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R Z3260 u128 128),Z7131,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3352,(R Z7203 u24 24),(R u65 Z24 65)⟩,⟨(R u93 Z1088 93),(R (R Z5122 u14 14) u78 78),(R (R Z7758 u64 64) u128 128),(R u93 Z1088 93)⟩,⟨Z1821,Z5760,Z1821,Z1821⟩,⟨(R u113 Z2615 113),Z6554,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3647,(R Z7332 u24 24),(R u65 Z232 65)⟩,⟨(R u93 Z1281 93),Z5233,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2041,Z5960,Z2041,Z2041⟩,⟨Z2785,Z6744,Z2785,Z2785⟩⟩,⟨⟨(R u1 Z408 1),Z3879,Z7535,(R u1 Z408 1)⟩,⟨Z1411,Z5499,Z1411,Z1411⟩,⟨Z2232,Z6134,Z2232,Z2232⟩,⟨Z2962,Z6870,Z2962,Z2962⟩⟩,⟨⟨(R u80 Z755 80),Z4872,(R Z7654 u24 24),(R u80 Z755 80)⟩,⟨(R u29 Z1566 29),Z5645,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2412 109),Z6386,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3054,Z7022,Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3424,(R Z7228 u24 24),(R u65 Z63 65)⟩,⟨Z1137,(R (R Z5139 u14 14) u78 78),(R (R Z7786 u64 64) u128 128),Z1137⟩,⟨Z1845,Z5787,Z1845,Z1845⟩,⟨Z2671,Z6596,Z2671,Z2671⟩⟩,⟨⟨(R Z298 u78 78),Z3759,Z7360,(R Z298 u78 78)⟩,⟨Z1337,(R (R Z5269 u39 39) u103 103),Z1337,Z1337⟩,⟨Z2069,Z5996,Z2069,Z2069⟩,⟨Z2828,Z6793,Z2828,Z2828⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4762 u14 14) u78 78),(R Z7568 u24 24),(R u76 Z501 76)⟩,⟨(R u76 Z1445 76),(R (R Z5543 u39 39) u103 103),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u44 Z2254 44),Z6184,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z2986,(R Z6905 u24 24),Z2986,Z2986⟩⟩,⟨⟨(R u20 Z897 20),Z4895,(R (R (R Z7681 u24 24) u64 64) u128 128),(R u20 Z897 20)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5673,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2499 49),Z6432,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z7083 u24 24),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3500,Z7252,(R u1 Z100 1)⟩,⟨Z1181,(R (R (R (R Z5157 u14 14) u39 39) u78 78) u103 103),(R (R Z7841 u64 64) u128 128),Z1181⟩,⟨Z1871,Z5814,Z1871,Z1871⟩,⟨Z2734,Z6666,Z2734,Z2734⟩⟩,⟨⟨(R Z351 u103 103),Z3811,Z7395,(R Z351 u103 103)⟩,⟨Z1357,Z5295,Z1357,Z1357⟩,⟨(R u109 Z2116 109),Z6034,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2867,Z6816,Z2867,Z2867⟩⟩,⟨⟨(R u76 Z544 76),Z4809,Z7592,(R u76 Z544 76)⟩,⟨(R u93 Z1487 93),Z5599,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2319 109),Z6226,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3005,Z6949,Z3005,Z3005⟩⟩,⟨⟨(R u20 Z941 20),(R (R Z5071 u14 14) u78 78),Z7703,(R u20 Z941 20)⟩,⟨(R Z1737 u33 33),Z5710,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u49 Z2530 49),(R Z6476 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3205 u128 128),(R Z7109 u24 24),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3614,Z7310,Z141⟩,⟨Z1231,(R (R Z5175 u14 14) u78 78),Z1231,Z1231⟩,⟨Z1957,Z5839,Z1957,Z1957⟩,⟨Z2769,(R (R Z6708 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨Z386,Z3849,(R Z7507 u24 24),Z386⟩,⟨Z1391,(R (R Z5446 u39 39) u103 103),Z1391,Z1391⟩,⟨Z2182,Z6090,Z2182,Z2182⟩,⟨Z2893,(R (R Z6838 u64 64) u128 128),Z2893,Z2893⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4840,(R Z7633 u24 24),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1505 29),Z5623,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2356 109),Z6276,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3034,Z6984,Z3034,Z3034⟩⟩,⟨⟨(R u20 Z999 20),(R (R Z5104 u14 14) u78 78),Z7730,(R u20 Z999 20)⟩,⟨(R (R Z1787 u33 33) u39 39),Z5734,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u49 Z2576 49),Z6512,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3318,Z7139,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3373,Z7209,Z35⟩,⟨(R Z1116 u24 24),(R (R Z5126 u14 14) u78 78),(R (R Z7767 u64 64) u128 128),(R Z1116 u24 24)⟩,⟨(R u44 Z1826 44),(R (R Z5766 u39 39) u103 103),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2628,Z6562,Z2628,Z2628⟩⟩,⟨⟨Z263,Z3679,(R Z7341 u24 24),Z263⟩,⟨(R u93 Z1293 93),Z5244,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2045,Z5968,Z2045,Z2045⟩,⟨Z2792,Z6758,Z2792,Z2792⟩⟩,⟨⟨(R u65 Z452 65),Z3885,(R (R Z7545 u64 64) u128 128),(R u65 Z452 65)⟩,⟨(R u20 Z1415 20),Z5522,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R Z2237 u108 108),Z6152,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2969,(R (R Z6877 u64 64) u128 128),Z2969,Z2969⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R Z4877 u39 39) u103 103),(R Z7661 u24 24),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u93 Z1580 93),Z5656,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2433 u103 103),(R (R Z6400 u64 64) u128 128),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R u44 Z3062 44),(R (R Z7035 u64 64) u128 128),(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3460,(R (R (R Z7237 u24 24) u64 64) u128 128),(R u65 Z67 65)⟩,⟨Z1144,(R (R Z5144 u14 14) u78 78),(R (R Z7795 u64 64) u128 128),Z1144⟩,⟨Z1851,(R (R Z5793 u39 39) u103 103),Z1851,Z1851⟩,⟨(R Z2678 u84 84),Z6608,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z308,Z3764,Z7367,Z308⟩,⟨Z1344,(R (R Z5277 u39 39) u103 103),Z1344,Z1344⟩,⟨Z2073,Z6008,Z2073,Z2073⟩,⟨(R Z2836 u103 103),Z6800,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z524,(R (R Z4766 u14 14) u78 78),(R Z7573 u24 24),Z524⟩,⟨Z1452,Z5555,Z1452,Z1452⟩,⟨(R u44 (R Z2265 u12 12) 44),Z6194,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨Z2990,Z6912,Z2990,Z2990⟩⟩,⟨⟨Z902,Z4902,(R (R (R Z7687 u24 24) u64 64) u128 128),Z902⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5681 u39 39) u103 103),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2508 113),Z6440,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7089,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3521,Z7267,(R u1 Z104 1)⟩,⟨Z1186,(R (R Z5162 u14 14) u78 78),(R (R Z7851 u64 64) u128 128),Z1186⟩,⟨(R u109 Z1917 109),(R (R Z5820 u39 39) u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2748,Z6676,Z2748,Z2748⟩⟩,⟨⟨Z357,Z3820,Z7490,Z357⟩,⟨Z1364,Z5310,Z1364,Z1364⟩,⟨Z2136,(R Z6056 u24 24),Z2136,Z2136⟩,⟨Z2873,(R Z6820 u24 24),Z2873,Z2873⟩⟩,⟨⟨(R u76 Z548 76),Z4814,Z7603,(R u76 Z548 76)⟩,⟨(R u93 Z1491 93),Z5605,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2323 109),Z6244,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3012,Z6961,Z3012,Z3012⟩⟩,⟨⟨Z980,(R (R Z5090 u14 14) u78 78),Z7708,Z980⟩,⟨Z1752,(R (R Z5717 u39 39) u103 103),Z1752,Z1752⟩,⟨(R u113 Z2549 113),(R Z6488 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3209,(R Z7115 u24 24),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3618,Z7316,(R u76 Z172 76)⟩,⟨Z1242,(R (R Z5180 u14 14) u78 78),Z1242,Z1242⟩,⟨Z1965,Z5844,Z1965,Z1965⟩,⟨Z2773,(R Z6719 u24 24),Z2773,Z2773⟩⟩,⟨⟨(R u80 Z390 80),Z3856,Z7513,(R u80 Z390 80)⟩,⟨Z1396,Z5457,Z1396,Z1396⟩,⟨(R Z2186 u108 108),(R (R Z6098 u64 64) u128 128),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u113 Z2928 113),Z6846,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z605 76),Z4846,(R Z7638 u24 24),(R u76 Z605 76)⟩,⟨(R u93 Z1528 93),(R (R Z5627 u39 39) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2361 109),Z6286,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3041,Z6992,Z3041,Z3041⟩⟩,⟨⟨(R u20 Z1009 20),(R (R Z5108 u14 14) u78 78),Z7735,(R u20 Z1009 20)⟩,⟨Z1799,Z5739,Z1799,Z1799⟩,⟨(R u49 Z2586 49),Z6524,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3324,Z7150,Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3331,Z7174,(R u1 Z5 1)⟩,⟨(R u29 Z1051 29),(R (R Z5114 u14 14) u78 78),Z7742,(R u29 Z1051 29)⟩,⟨(R (R Z1813 u97 97) u103 103),Z5752,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 Z2602 113),Z6534,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3635,Z7321,(R Z190 u84 84)⟩,⟨Z1251,(R (R Z5189 u14 14) u78 78),Z1251,Z1251⟩,⟨Z1971,Z5852,Z1971,Z1971⟩,⟨Z2778,(R (R Z6730 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨Z395,Z3868,Z7522,Z395⟩,⟨Z1404,Z5476,Z1404,Z1404⟩,⟨(R u44 Z2197 44),Z6114,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2946,Z6854,Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4856,(R Z7644 u24 24),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1552 u78 78),Z5634,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 Z2385 45),(R Z6356 u24 24),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3046,Z7001,Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3385,(R Z7215 u24 24),(R u1 Z40 1)⟩,⟨Z1125,(R (R Z5131 u14 14) u78 78),Z7773,Z1125⟩,⟨(R u44 Z1832 44),Z5772,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2649,Z6578,Z2649,Z2649⟩⟩,⟨⟨Z285,Z3729,Z7351,Z285⟩,⟨Z1322,Z5251,Z1322,Z1322⟩,⟨Z2050,(R Z5982 u24 24),Z2050,Z2050⟩,⟨(R Z2811 u39 39),Z6769,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4755 u14 14) u78 78),Z7557,(R Z483 u12 12)⟩,⟨(R u20 Z1424 20),Z5532,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u44 Z2243 44),Z6162,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2976,Z6887,Z2976,Z2976⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z4882 u39 39) u103 103),(R (R (R Z7666 u24 24) u64 64) u128 128),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u93 Z1592 93),(R (R Z5664 u39 39) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u80 Z2470 80),Z6410,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R Z3074 u64 64),Z7048,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3467,Z7243,Z87⟩,⟨Z1167,(R (R (R (R Z5149 u14 14) u39 39) u78 78) u103 103),(R (R Z7807 u64 64) u128 128),Z1167⟩,⟨Z1863,Z5800,Z1863,Z1863⟩,⟨(R u113 Z2708 113),(R (R Z6626 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z332,Z3774,(R (R Z7376 u64 64) u128 128),Z332⟩,⟨Z1350,(R (R Z5286 u39 39) u103 103),Z1350,Z1350⟩,⟨(R Z2079 u103 103),Z6020,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2841,(R Z6806 u24 24),Z2841,Z2841⟩⟩,⟨⟨(R Z536 u12 12),Z4781,Z7580,(R Z536 u12 12)⟩,⟨(R u29 Z1473 29),(R (R Z5564 u39 39) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2312 45),Z6210,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2995,Z6923,Z2995,Z2995⟩⟩,⟨⟨Z929,(R (R Z5062 u14 14) u78 78),Z7693,Z929⟩,⟨Z1712,Z5690,Z1712,Z1712⟩,⟨Z2522,(R Z6452 u24 24),Z2522,Z2522⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7095 u24 24),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3564,(R (R Z7282 u64 64) u128 128),(R u65 Z125 65)⟩,⟨Z1196,(R (R (R (R Z5167 u14 14) u39 39) u78 78) u103 103),Z1196,Z1196⟩,⟨Z1940,(R (R Z5825 u39 39) u103 103),Z1940,Z1940⟩,⟨Z2755,Z6692,Z2755,Z2755⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3827,Z7498,(R (R Z378 u16 16) u24 24)⟩,⟨Z1376,Z5433,Z1376,Z1376⟩,⟨(R u44 Z2152 44),Z6066,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2885,(R Z6827 u24 24),Z2885,Z2885⟩⟩,⟨⟨Z556,Z4827,Z7620,Z556⟩,⟨(R u93 Z1496 93),Z5611,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2329,Z6254,Z2329,Z2329⟩,⟨Z3026,(R Z6974 u24 24),Z3026,Z3026⟩⟩,⟨⟨(R (R Z986 u81 81) u84 84),(R (R Z5096 u14 14) u78 78),Z7720,(R (R Z986 u81 81) u84 84)⟩,⟨Z1758,(R (R Z5726 u39 39) u103 103),Z1758,Z1758⟩,⟨(R u113 Z2554 113),Z6494,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3256,Z7124,Z3256,Z3256⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3339,Z7183,(R u65 Z19 65)⟩,⟨(R u93 Z1077 93),(R (R Z5118 u14 14) u78 78),(R (R Z7747 u64 64) u128 128),(R u93 Z1077 93)⟩,⟨Z1818,Z5757,Z1818,Z1818⟩,⟨(R u113 Z2612 113),Z6546,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3642,Z7326,(R u1 Z206 1)⟩,⟨(R u29 Z1255 29),Z5213,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1975,Z5954,Z1975,Z1975⟩,⟨Z2782,(R Z6736 u24 24),Z2782,Z2782⟩⟩,⟨⟨(R u80 Z399 80),Z3876,(R (R Z7530 u64 64) u128 128),(R u80 Z399 80)⟩,⟨Z1408,Z5492,Z1408,Z1408⟩,⟨Z2229,Z6126,Z2229,Z2229⟩,⟨Z2958,Z6861,Z2958,Z2958⟩⟩,⟨⟨(R Z746 u16 16),Z4864,(R Z7650 u24 24),(R Z746 u16 16)⟩,⟨(R u29 Z1556 29),Z5641,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2398 45),Z6368,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3050,Z7010,Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3413,Z7221,(R u1 Z44 1)⟩,⟨Z1134,(R (R Z5136 u14 14) u78 78),Z7783,Z1134⟩,⟨(R u44 Z1836 44),Z5778,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2665,Z6588,Z2665,Z2665⟩⟩,⟨⟨(R Z295 u78 78),Z3741,Z7356,(R Z295 u78 78)⟩,⟨Z1329,(R (R Z5260 u39 39) u103 103),Z1329,Z1329⟩,⟨(R Z2055 u39 39),Z5990,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2818,Z6774,Z2818,Z2818⟩⟩,⟨⟨Z495,(R (R Z4759 u14 14) u78 78),(R (R Z7565 u64 64) u128 128),Z495⟩,⟨Z1440,Z5540,Z1440,Z1440⟩,⟨(R u44 Z2248 44),Z6172,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z2983,(R (R Z6900 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨Z883,Z4888,(R Z7676 u24 24),Z883⟩,⟨Z1604,Z5669,Z1604,Z1604⟩,⟨(R u49 Z2491 49),Z6420,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3093,Z7066,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3495,Z7248,(R u1 Z91 1)⟩,⟨Z1177,(R (R Z5154 u14 14) u78 78),(R (R Z7817 u64 64) u128 128),Z1177⟩,⟨(R Z1868 u108 108),Z5811,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2720 113),Z6660,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z348 u103 103),Z3795,(R (R Z7387 u64 64) u128 128),(R Z348 u103 103)⟩,⟨Z1354,(R (R Z5290 u39 39) u103 103),Z1354,Z1354⟩,⟨(R u45 Z2084 45),(R (R Z6028 u64 64) u128 128),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6812,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4805 u39 39) u103 103),(R (R Z7587 u64 64) u128 128),(R u76 Z541 76)⟩,⟨(R u93 Z1484 93),Z5591,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2316 109),Z6220,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2999,Z6946,Z2999,Z2999⟩⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R (R Z5067 u14 14) u78 78),Z7697,(R (R Z933 u81 81) u84 84)⟩,⟨(R Z1734 u33 33),Z5705,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u49 Z2527 49),(R Z6464 u24 24),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3183,(R (R Z7106 u64 64) u128 128),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3589,Z7307,(R u65 Z129 65)⟩,⟨Z1200,(R (R (R (R Z5171 u14 14) u39 39) u78 78) u103 103),Z1200,Z1200⟩,⟨Z1953,(R (R Z5834 u39 39) u103 103),Z1953,Z1953⟩,⟨Z2763,(R (R Z6700 u64 64) u128 128),Z2763,Z2763⟩⟩,⟨⟨Z382,Z3845,(R Z7502 u24 24),Z382⟩,⟨Z1383,Z5438,Z1383,Z1383⟩,⟨Z2172,Z6080,Z2172,Z2172⟩,⟨(R Z2890 u128 128),Z6833,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u76 Z593 76),Z4836,(R (R Z7629 u64 64) u128 128),(R u76 Z593 76)⟩,⟨(R u29 Z1501 29),Z5616,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2334 45),Z6264,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3031,(R (R (R Z6981 u24 24) u64 64) u128 128),Z3031,Z3031⟩⟩,⟨⟨(R u20 Z993 20),(R (R Z5101 u14 14) u78 78),Z7724,(R u20 Z993 20)⟩,⟨(R Z1762 u97 97),(R (R Z5730 u39 39) u103 103),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2558 113),Z6502,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R Z3261 u128 128),Z7133,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3355,Z7204,(R u65 Z25 65)⟩,⟨(R Z1091 u81 81),(R (R Z5123 u14 14) u78 78),Z7760,(R Z1091 u81 81)⟩,⟨Z1822,(R (R Z5762 u39 39) u103 103),Z1822,Z1822⟩,⟨(R u113 Z2616 113),Z6556,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3649,(R Z7333 u24 24),(R u65 Z233 65)⟩,⟨(R u93 Z1286 93),Z5234,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2042,Z5962,Z2042,Z2042⟩,⟨Z2786,Z6746,Z2786,Z2786⟩⟩,⟨⟨(R u65 Z441 65),Z3880,Z7536,(R u65 Z441 65)⟩,⟨Z1412,Z5501,Z1412,Z1412⟩,⟨Z2233,Z6138,Z2233,Z2233⟩,⟨Z2964,Z6871,Z2964,Z2964⟩⟩,⟨⟨(R u80 Z757 80),Z4873,(R Z7655 u24 24),(R u80 Z757 80)⟩,⟨(R u29 Z1567 29),Z5648,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2420 109),Z6390,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u44 Z3055 44),Z7025,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3427,(R Z7229 u24 24),(R u65 Z64 65)⟩,⟨Z1140,(R (R (R (R Z5140 u14 14) u39 39) u78 78) u103 103),(R (R Z7790 u64 64) u128 128),Z1140⟩,⟨Z1847,(R (R Z5790 u39 39) u103 103),Z1847,Z1847⟩,⟨Z2675,(R (R Z6598 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨(R Z299 u78 78),Z3761,(R (R Z7361 u64 64) u128 128),(R Z299 u78 78)⟩,⟨Z1341,Z5270,Z1341,Z1341⟩,⟨Z2070,Z5998,Z2070,Z2070⟩,⟨Z2831,(R Z6794 u24 24),Z2831,Z2831⟩⟩,⟨⟨Z505,(R (R Z4763 u14 14) u78 78),(R Z7569 u24 24),Z505⟩,⟨Z1446,Z5544,Z1446,Z1446⟩,⟨(R u44 Z2259 44),(R Z6188 u24 24),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z2987,Z6906,Z2987,Z2987⟩⟩,⟨⟨(R u20 Z898 20),Z4896,(R Z7683 u24 24),(R u20 Z898 20)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5676,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6434,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨(R Z3102 u108 108),Z7084,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3503,Z7253,(R u1 Z101 1)⟩,⟨Z1182,(R (R Z5158 u14 14) u78 78),(R (R Z7842 u64 64) u128 128),Z1182⟩,⟨(R (R Z1894 u33 33) u39 39),Z5815,(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨Z2736,Z6668,Z2736,Z2736⟩⟩,⟨⟨(R Z352 u103 103),Z3813,(R (R Z7396 u64 64) u128 128),(R Z352 u103 103)⟩,⟨Z1358,Z5296,Z1358,Z1358⟩,⟨(R u109 Z2121 109),Z6036,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2869,(R (R Z6817 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u76 Z545 76),Z4810,Z7593,(R u76 Z545 76)⟩,⟨(R u93 Z1488 93),(R (R Z5600 u39 39) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2320 109),(R (R Z6232 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3006,Z6950,Z3006,Z3006⟩⟩,⟨⟨(R u20 Z945 20),(R (R Z5072 u14 14) u78 78),(R (R Z7704 u64 64) u128 128),(R u20 Z945 20)⟩,⟨Z1749,Z5711,Z1749,Z1749⟩,⟨(R u49 Z2531 49),(R Z6479 u24 24),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3206 u128 128),(R Z7110 u24 24),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3615,Z7311,(R u20 Z157 20)⟩,⟨Z1235,(R (R Z5176 u14 14) u78 78),Z1235,Z1235⟩,⟨Z1960,Z5840,Z1960,Z1960⟩,⟨Z2770,(R (R Z6710 u64 64) u128 128),Z2770,Z2770⟩⟩,⟨⟨(R u80 Z387 80),Z3852,(R Z7510 u24 24),(R u80 Z387 80)⟩,⟨Z1393,Z5447,Z1393,Z1393⟩,⟨(R Z2183 u108 108),Z6092,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u49 Z2895 49),Z6839,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4841 u39 39) u103 103),(R Z7634 u24 24),(R u76 Z599 76)⟩,⟨(R u29 Z1507 29),Z5624,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2357 109),Z6280,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3035,Z6987,Z3035,Z3035⟩⟩,⟨⟨(R u20 Z1003 20),(R (R Z5105 u14 14) u78 78),(R (R Z7731 u64 64) u128 128),(R u20 Z1003 20)⟩,⟨(R (R Z1788 u33 33) u39 39),Z5735,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u49 Z2577 49),Z6516,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3319,Z7143,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3378,Z7210,(R u1 Z36 1)⟩,⟨(R Z1117 u24 24),(R (R Z5127 u14 14) u78 78),(R (R Z7768 u64 64) u128 128),(R Z1117 u24 24)⟩,⟨(R u44 Z1827 44),(R (R Z5767 u39 39) u103 103),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u20 Z2644 20),Z6564,(R u20 Z2644 20),(R u20 Z2644 20)⟩⟩,⟨⟨Z270,Z3689,(R (R (R Z7342 u24 24) u64 64) u128 128),Z270⟩,⟨(R Z1304 u81 81),Z5245,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2046,Z5974,Z2046,Z2046⟩,⟨Z2796,(R (R Z6763 u64 64) u128 128),Z2796,Z2796⟩⟩,⟨⟨Z455,Z3886,Z7552,Z455⟩,⟨Z1417,Z5523,Z1417,Z1417⟩,⟨(R Z2238 u108 108),Z6154,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2970,Z6879,Z2970,Z2970⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z4878 u39 39) u103 103),(R Z7662 u24 24),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1581 93),Z5659,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2435,(R Z6402 u24 24),Z2435,Z2435⟩,⟨(R u44 Z3066 44),Z7037,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3462,Z7238,(R u65 Z68 65)⟩,⟨Z1145,(R (R Z5145 u14 14) u78 78),(R (R Z7796 u64 64) u128 128),Z1145⟩,⟨Z1854,(R (R Z5794 u39 39) u103 103),Z1854,Z1854⟩,⟨(R Z2679 u84 84),Z6612,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨Z314,Z3765,Z7368,Z314⟩,⟨Z1346,Z5278,Z1346,Z1346⟩,⟨Z2075,Z6012,Z2075,Z2075⟩,⟨(R Z2837 u103 103),Z6801,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z525,(R (R Z4767 u14 14) u78 78),(R Z7576 u24 24),Z525⟩,⟨(R u76 Z1455 76),(R (R Z5560 u39 39) u103 103),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u44 (R Z2266 u12 12) 44),Z6196,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z2991,Z6913,Z2991,Z2991⟩⟩,⟨⟨(R Z908 u17 17),(R (R Z5058 u14 14) u78 78),Z7688,(R Z908 u17 17)⟩,⟨(R u80 Z1638 80),(R (R Z5682 u39 39) u103 103),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2511 113),Z6444,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7091,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3528,Z7269,(R u65 Z115 65)⟩,⟨Z1190,(R (R Z5163 u14 14) u78 78),(R (R Z7852 u64 64) u128 128),Z1190⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z5821 u39 39) u103 103),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2749,Z6680,Z2749,Z2749⟩⟩,⟨⟨Z360,Z3821,Z7491,Z360⟩,⟨Z1366,Z5311,Z1366,Z1366⟩,⟨(R u44 Z2139 44),Z6058,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2876,(R Z6821 u24 24),Z2876,Z2876⟩⟩,⟨⟨Z550,(R (R Z4818 u39 39) u103 103),(R (R Z7604 u64 64) u128 128),Z550⟩,⟨(R u93 Z1492 93),Z5606,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2324 109),(R Z6246 u24 24),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3016,Z6969,Z3016,Z3016⟩⟩,⟨⟨Z981,(R (R Z5091 u14 14) u78 78),Z7709,Z981⟩,⟨Z1753,Z5718,Z1753,Z1753⟩,⟨(R u113 Z2550 113),(R (R (R Z6489 u24 24) u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3211,(R Z7116 u24 24),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3619,Z7317,(R u76 Z176 76)⟩,⟨Z1243,(R (R Z5181 u14 14) u78 78),Z1243,Z1243⟩,⟨Z1966,Z5845,Z1966,Z1966⟩,⟨Z2774,Z6720,Z2774,Z2774⟩⟩,⟨⟨Z391,Z3857,Z7516,Z391⟩,⟨Z1400,Z5459,Z1400,Z1400⟩,⟨Z2187,(R (R Z6100 u64 64) u128 128),Z2187,Z2187⟩,⟨(R u113 Z2933 113),(R (R Z6847 u64 64) u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4847,(R Z7640 u24 24),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1530 93),(R (R Z5628 u39 39) u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2363 109),Z6288,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3042,Z6995,Z3042,Z3042⟩⟩,⟨⟨(R (R u20 Z1011 20) u24 24),(R (R Z5109 u14 14) u78 78),Z7736,(R (R u20 Z1011 20) u24 24)⟩,⟨Z1800,Z5740,Z1800,Z1800⟩,⟨(R u49 Z2587 49),Z6526,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3325,(R (R Z7151 u64 64) u128 128),Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3333,Z7175,(R u1 Z9 1)⟩,⟨(R Z1065 u17 17),(R (R Z5115 u14 14) u78 78),Z7743,(R Z1065 u17 17)⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z5753 u39 39) u103 103),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2603 113),Z6536,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z194,Z3637,Z7322,Z194⟩,⟨(R Z1252 u84 84),(R (R Z5190 u14 14) u78 78),(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨Z1972,Z5857,Z1972,Z1972⟩,⟨Z2779,Z6732,Z2779,Z2779⟩⟩,⟨⟨(R u80 Z396 80),Z3873,Z7525,(R u80 Z396 80)⟩,⟨Z1405,Z5488,Z1405,Z1405⟩,⟨(R u44 Z2198 44),Z6115,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2947,(R (R Z6855 u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4858,(R Z7646 u24 24),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1553,Z5635,Z1553,Z1553⟩,⟨(R u45 Z2386 45),Z6358,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3047,Z7003,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3390,Z7216,(R u1 Z41 1)⟩,⟨Z1127,(R (R Z5132 u14 14) u78 78),Z7774,Z1127⟩,⟨(R u44 Z1833 44),Z5773,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2659,Z6580,Z2659,Z2659⟩⟩,⟨⟨Z289,Z3730,(R (R Z7352 u64 64) u128 128),Z289⟩,⟨Z1323,Z5252,Z1323,Z1323⟩,⟨(R Z2051 u39 39),(R Z5984 u24 24),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R Z2812 u39 39),Z6770,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R (R Z4756 u14 14) u78 78),Z7558,(R (R Z485 u12 12) u14 14)⟩,⟨Z1426,Z5533,Z1426,Z1426⟩,⟨(R u44 Z2244 44),(R (R Z6166 u64 64) u128 128),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z2978,(R Z6889 u24 24),Z2978,Z2978⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4885,(R Z7673 u24 24),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1593 93),Z5665,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u80 Z2476 80),Z6412,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3080,(R (R Z7052 u64 64) u128 128),Z3080,Z3080⟩⟩⟩,⟨⟨⟨Z88,Z3488,Z7244,Z88⟩,⟨Z1168,(R (R Z5150 u14 14) u78 78),(R (R Z7811 u64 64) u128 128),Z1168⟩,⟨(R Z1865 u108 108),Z5801,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2713 113),(R (R Z6628 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z340,Z3783,Z7383,Z340⟩,⟨Z1351,(R (R Z5287 u39 39) u103 103),Z1351,Z1351⟩,⟨(R Z2080 u103 103),Z6022,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2843,Z6807,Z2843,Z2843⟩⟩,⟨⟨(R Z537 u12 12),Z4782,Z7582,(R Z537 u12 12)⟩,⟨(R u29 Z1474 29),(R (R Z5565 u39 39) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2313 109),Z6212,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2996,Z6926,Z2996,Z2996⟩⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R (R Z5064 u14 14) u78 78),Z7694,(R (R Z930 u81 81) u84 84)⟩,⟨Z1723,Z5691,Z1723,Z1723⟩,⟨(R u49 Z2523 49),(R Z6456 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3158,Z7097,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3566,Z7284,(R u65 Z126 65)⟩,⟨Z1197,(R (R (R (R Z5168 u14 14) u39 39) u78 78) u103 103),Z1197,Z1197⟩,⟨Z1943,(R (R Z5827 u39 39) u103 103),Z1943,Z1943⟩,⟨Z2757,Z6694,Z2757,Z2757⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3829,Z7499,(R (R Z379 u16 16) u24 24)⟩,⟨Z1380,Z5434,Z1380,Z1380⟩,⟨Z2156,Z6068,Z2156,Z2156⟩,⟨(R Z2887 u128 128),(R (R (R Z6828 u24 24) u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z557,(R (R Z4830 u39 39) u103 103),Z7621,Z557⟩,⟨(R u93 Z1497 93),Z5613,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2330 45),Z6256,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3028,(R Z6976 u24 24),Z3028,Z3028⟩⟩,⟨⟨(R Z988 u81 81),(R (R Z5098 u14 14) u78 78),Z7721,(R Z988 u81 81)⟩,⟨(R Z1759 u97 97),(R (R Z5727 u39 39) u103 103),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2555 113),Z6496,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R Z3258 u128 128),(R (R Z7127 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3341,(R (R Z7187 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u93 Z1082 93),(R (R (R (R Z5119 u14 14) u39 39) u78 78) u103 103),Z7754,(R u93 Z1082 93)⟩,⟨Z1819,Z5758,Z1819,Z1819⟩,⟨(R u113 Z2613 113),Z6548,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3644,Z7328,(R u65 Z221 65)⟩,⟨(R u29 Z1260 29),(R (R Z5227 u39 39) u103 103),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1976,Z5956,Z1976,Z1976⟩,⟨Z2783,Z6737,Z2783,Z2783⟩⟩,⟨⟨Z402,Z3877,Z7533,Z402⟩,⟨Z1409,Z5493,Z1409,Z1409⟩,⟨Z2230,Z6130,Z2230,Z2230⟩,⟨Z2959,(R (R Z6862 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R Z747 u16 16),Z4865,(R (R (R Z7651 u24 24) u64 64) u128 128),(R Z747 u16 16)⟩,⟨(R u29 Z1557 29),Z5643,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2409 109),Z6378,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3051,Z7014,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3417,Z7222,(R u1 Z45 1)⟩,⟨Z1135,(R (R Z5137 u14 14) u78 78),Z7784,Z1135⟩,⟨Z1837,Z5783,Z1837,Z1837⟩,⟨Z2666,Z6592,Z2666,Z2666⟩⟩,⟨⟨Z296,Z3756,Z7357,Z296⟩,⟨Z1330,Z5265,Z1330,Z1330⟩,⟨Z2067,Z5992,Z2067,Z2067⟩,⟨Z2820,Z6775,Z2820,Z2820⟩⟩,⟨⟨(R u76 Z499 76),(R (R (R (R Z4760 u14 14) u39 39) u78 78) u103 103),(R (R Z7566 u64 64) u128 128),(R u76 Z499 76)⟩,⟨(R u76 Z1442 76),Z5541,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u44 Z2250 44),Z6178,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z2984,Z6903,Z2984,Z2984⟩⟩,⟨⟨(R u20 Z894 20),Z4891,(R (R (R Z7677 u24 24) u64 64) u128 128),(R u20 Z894 20)⟩,⟨Z1606,Z5671,Z1606,Z1606⟩,⟨(R u49 Z2492 49),Z6426,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R (R Z3099 u108 108) u128 128),(R (R Z7067 u64 64) u128 128),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3496,Z7249,(R u1 Z92 1)⟩,⟨Z1179,(R (R Z5155 u14 14) u78 78),Z7833,Z1179⟩,⟨(R Z1869 u108 108),Z5812,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2726 113),Z6662,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3797,(R (R Z7391 u64 64) u128 128),(R Z349 u103 103)⟩,⟨Z1355,(R (R Z5291 u39 39) u103 103),Z1355,Z1355⟩,⟨(R u109 Z2110 109),Z6030,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2865 u24 24) u64 64),Z6813,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u76 Z542 76),Z4806,Z7589,(R u76 Z542 76)⟩,⟨(R u93 Z1485 93),Z5596,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2317 109),Z6222,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3000,(R Z6947 u24 24),Z3000,Z3000⟩⟩,⟨⟨(R Z934 u81 81),(R (R Z5069 u14 14) u78 78),Z7699,(R Z934 u81 81)⟩,⟨(R Z1735 u33 33),Z5708,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 Z2528 49),(R Z6470 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3201,(R Z7107 u24 24),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3591,(R Z7308 u24 24),(R u65 Z130 65)⟩,⟨Z1229,(R (R Z5172 u14 14) u78 78),Z1229,Z1229⟩,⟨Z1954,(R (R Z5835 u39 39) u103 103),Z1954,Z1954⟩,⟨Z2764,Z6704,Z2764,Z2764⟩⟩,⟨⟨(R u80 Z384 80),Z3847,(R Z7503 u24 24),(R u80 Z384 80)⟩,⟨Z1388,Z5441,Z1388,Z1388⟩,⟨Z2179,Z6084,Z2179,Z2179⟩,⟨(R Z2891 u128 128),Z6834,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u76 Z594 76),Z4838,(R (R Z7631 u64 64) u128 128),(R u76 Z594 76)⟩,⟨(R u29 Z1502 29),(R (R Z5617 u39 39) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2335 45),Z6270,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3032,Z6982,Z3032,Z3032⟩⟩,⟨⟨(R u20 Z997 20),(R (R Z5102 u14 14) u78 78),(R (R Z7726 u64 64) u128 128),(R u20 Z997 20)⟩,⟨(R Z1763 u97 97),(R (R Z5731 u39 39) u103 103),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2574,Z6504,Z2574,Z2574⟩,⟨Z3263,(R (R Z7136 u64 64) u128 128),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3359,Z7205,(R u65 Z28 65)⟩,⟨Z1095,(R (R Z5124 u14 14) u78 78),(R (R Z7762 u64 64) u128 128),Z1095⟩,⟨(R u44 Z1823 44),(R (R Z5764 u39 39) u103 103),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2617 113),Z6558,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z244,Z3651,(R Z7335 u24 24),Z244⟩,⟨(R u93 Z1287 93),(R (R Z5239 u39 39) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2043,Z5964,Z2043,Z2043⟩,⟨Z2787,(R Z6752 u24 24),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z446 65),Z3881,Z7537,(R u65 Z446 65)⟩,⟨Z1413,Z5504,Z1413,Z1413⟩,⟨Z2235,Z6146,Z2235,Z2235⟩,⟨Z2965,Z6872,Z2965,Z2965⟩⟩,⟨⟨(R u80 Z759 80),Z4874,(R Z7657 u24 24),(R u80 Z759 80)⟩,⟨(R u29 Z1568 29),Z5650,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2421 109),Z6394,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u44 Z3060 44),(R (R Z7026 u64 64) u128 128),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3428,(R Z7230 u24 24),(R u65 Z65 65)⟩,⟨Z1142,(R (R Z5141 u14 14) u78 78),(R (R Z7793 u64 64) u128 128),Z1142⟩,⟨Z1848,(R (R Z5791 u39 39) u103 103),Z1848,Z1848⟩,⟨(R Z2676 u84 84),(R (R Z6600 u64 64) u128 128),(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨Z300,Z3762,Z7362,Z300⟩,⟨Z1342,Z5274,Z1342,Z1342⟩,⟨Z2071,Z6000,Z2071,Z2071⟩,⟨(R Z2834 u103 103),Z6795,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4764 u14 14) u78 78),(R Z7570 u24 24),(R Z510 u78 78)⟩,⟨(R u76 Z1449 76),Z5548,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u44 Z2263 44),Z6190,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z2988,Z6907,Z2988,Z2988⟩⟩,⟨⟨Z900,Z4899,(R (R (R Z7684 u24 24) u64 64) u128 128),Z900⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5679,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2506 113),Z6436,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3103 u108 108) u128 128),Z7085,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3505,Z7259,(R u1 Z102 1)⟩,⟨Z1183,(R (R Z5159 u14 14) u78 78),(R (R Z7847 u64 64) u128 128),Z1183⟩,⟨(R u109 Z1905 109),Z5816,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2742,(R (R Z6670 u64 64) u128 128),Z2742,Z2742⟩⟩,⟨⟨Z353,Z3816,(R (R Z7397 u64 64) u128 128),Z353⟩,⟨Z1359,Z5297,Z1359,Z1359⟩,⟨(R u109 Z2122 109),Z6046,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2870,(R Z6818 u24 24),Z2870,Z2870⟩⟩,⟨⟨(R u76 Z546 76),Z4811,(R (R Z7596 u64 64) u128 128),(R u76 Z546 76)⟩,⟨(R u93 Z1489 93),Z5601,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2321 109),Z6238,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3009,Z6955,Z3009,Z3009⟩⟩,⟨⟨(R Z962 u17 17),(R (R Z5088 u14 14) u78 78),Z7706,(R Z962 u17 17)⟩,⟨Z1750,Z5713,Z1750,Z1750⟩,⟨(R u49 Z2532 49),(R Z6480 u24 24),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3207 u128 128),(R Z7112 u24 24),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3616,Z7314,(R u20 Z160 20)⟩,⟨Z1236,(R (R Z5177 u14 14) u78 78),Z1236,Z1236⟩,⟨Z1962,Z5841,Z1962,Z1962⟩,⟨Z2771,(R (R Z6712 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨(R u80 Z388 80),Z3854,(R (R (R Z7511 u24 24) u64 64) u128 128),(R u80 Z388 80)⟩,⟨Z1394,Z5451,Z1394,Z1394⟩,⟨(R Z2184 u108 108),Z6094,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u113 Z2921 113),Z6840,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4842,(R Z7635 u24 24),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1509 29),(R (R Z5625 u39 39) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2358 109),Z6282,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3037,Z6989,Z3037,Z3037⟩⟩,⟨⟨(R u20 Z1004 20),(R (R Z5106 u14 14) u78 78),(R (R Z7732 u64 64) u128 128),(R u20 Z1004 20)⟩,⟨(R Z1789 u33 33),Z5736,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2578 49),Z6518,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3320,(R (R Z7144 u64 64) u128 128),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3380,Z7212,(R u1 Z37 1)⟩,⟨(R Z1119 u24 24),(R (R Z5128 u14 14) u78 78),Z7770,(R Z1119 u24 24)⟩,⟨(R u44 Z1829 44),Z5768,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u20 Z2646 20),(R (R Z6566 u64 64) u128 128),(R u20 Z2646 20),(R u20 Z2646 20)⟩⟩,⟨⟨Z276,Z3691,Z7343,Z276⟩,⟨Z1307,Z5247,Z1307,Z1307⟩,⟨Z2047,Z5976,Z2047,Z2047⟩,⟨Z2802,Z6765,Z2802,Z2802⟩⟩,⟨⟨Z459,(R (R Z4751 u14 14) u78 78),Z7554,Z459⟩,⟨(R u20 Z1418 20),(R (R Z5524 u39 39) u103 103),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R Z2239 u108 108),Z6156,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2972,(R (R Z6880 u64 64) u128 128),Z2972,Z2972⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z4879 u39 39) u103 103),(R Z7663 u24 24),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1583 93),Z5660,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u44 Z2440 44),(R Z6404 u24 24),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3067,Z7039,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3463,Z7239,(R u65 Z69 65)⟩,⟨Z1146,(R (R Z5146 u14 14) u78 78),Z7804,Z1146⟩,⟨Z1856,(R (R Z5795 u39 39) u103 103),Z1856,Z1856⟩,⟨(R Z2680 u84 84),Z6616,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨Z317,Z3767,(R (R Z7369 u64 64) u128 128),Z317⟩,⟨Z1347,Z5283,Z1347,Z1347⟩,⟨Z2076,Z6014,Z2076,Z2076⟩,⟨(R Z2838 u103 103),Z6803,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z530,Z4772,(R (R (R Z7577 u24 24) u64 64) u128 128),Z530⟩,⟨(R u76 Z1458 76),(R (R Z5561 u39 39) u103 103),(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u44 (R Z2267 u12 12) 44),Z6198,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z2992,Z6918,Z2992,Z2992⟩⟩,⟨⟨Z926,(R (R Z5059 u14 14) u78 78),Z7689,Z926⟩,⟨(R u80 Z1640 80),(R (R Z5683 u39 39) u103 103),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2512 113),(R (R Z6446 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7092,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3531,(R (R Z7271 u64 64) u128 128),(R u65 Z116 65)⟩,⟨Z1193,(R (R Z5164 u14 14) u78 78),Z1193,Z1193⟩,⟨Z1924,(R (R Z5822 u39 39) u103 103),Z1924,Z1924⟩,⟨Z2750,(R (R Z6686 u64 64) u128 128),Z2750,Z2750⟩⟩,⟨⟨Z366,Z3823,Z7492,Z366⟩,⟨Z1368,Z5419,Z1368,Z1368⟩,⟨(R u44 Z2140 44),Z6060,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2878,(R Z6823 u24 24),Z2878,Z2878⟩⟩,⟨⟨Z551,Z4823,Z7606,Z551⟩,⟨(R u93 Z1493 93),Z5608,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2325 109),(R Z6248 u24 24),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3017,(R (R Z6970 u64 64) u128 128),Z3017,Z3017⟩⟩,⟨⟨(R (R Z983 u81 81) u84 84),(R (R Z5092 u14 14) u78 78),(R (R Z7711 u64 64) u128 128),(R (R Z983 u81 81) u84 84)⟩,⟨Z1754,Z5720,Z1754,Z1754⟩,⟨(R u113 Z2551 113),(R (R (R Z6490 u24 24) u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3233 u64 64),(R (R (R Z7117 u24 24) u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3620,Z7318,(R u76 Z178 76)⟩,⟨(R Z1248 u84 84),(R (R Z5182 u14 14) u78 78),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z1967,Z5847,Z1967,Z1967⟩,⟨Z2775,Z6721,Z2775,Z2775⟩⟩,⟨⟨Z392,Z3860,Z7519,Z392⟩,⟨Z1401,Z5464,Z1401,Z1401⟩,⟨(R Z2188 u108 108),Z6102,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u113 Z2934 113),Z6848,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4848,(R Z7641 u24 24),(R (R u76 Z615 76) u108 108)⟩,⟨(R u93 Z1531 93),(R (R Z5629 u39 39) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2381 u78 78),(R (R Z6290 u64 64) u128 128),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3043,Z6996,Z3043,Z3043⟩⟩,⟨⟨Z1042,(R (R Z5111 u14 14) u78 78),Z7738,Z1042⟩,⟨Z1801,Z5743,Z1801,Z1801⟩,⟨(R u49 Z2588 49),Z6528,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3326,Z7158,Z3326,Z3326⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40115 ok40115)
