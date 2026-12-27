import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s27365 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 6420169578360718196752) (lf 90119) (lf 90119)) (node (lf 3691372583) (lf 139649654702126) (lf 3691372583) (lf 3691372583)) (node (lf 12953575599) (lf 1228822) (lf 12953575599) (lf 12953575599)) (lf 15638241481)) (node (node (lf 42333143965709) (lf 6346382606463792283672) (lf 42333143965709) (lf 42333143965709)) (node (lf 8707709976289488486564) (lf 123158724870216) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912455598217) (lf 2015350) (lf 114912455598217) (lf 114912455598217)) (lf 132507192107241)) (node (node (lf 97316510998665) (lf 9371720694350722990108) (lf 97316510998665) (lf 97316510998665)) (node (lf 8855301943827497320592) (lf 8560036922513145774088) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16309215443) (lf 135251742343216) (lf 16309215443) (lf 16309215443)) (lf 8523800687)) (node (node (lf 100615985488007) (lf 7822338308443889827870) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076653869361651826838) (lf 8560172032700990390284) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15101321375) (lf 3522871))) (node (node (node (lf 10000375941) (lf 6420241635954756255760) (lf 10000375941) (lf 10000375941)) (node (lf 7046832167) (lf 131953475846196) (lf 7046832167) (lf 7046832167)) (node (lf 869299194305118384) (lf 114359276273686) (lf 869299194305118384) (lf 869299194305118384)) (lf 132507057873069)) (node (node (lf 112710479093893) (lf 94568200896536) (lf 112710479093893) (lf 112710479093893)) (node (lf 105015240155303) (lf 139652339056726) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535388872717) (lf 8781478931584518651940) (lf 44535388872717) (lf 44535388872717)) (lf 7986913395)) (node (node (lf 945853788350218387) (lf 105563585773596) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 64325255864341) (lf 107761266884616) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098995421161226388) (lf 8781695115361749106744) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3318163)) (node (node (lf 1261038683667218452) (lf 95669054717996) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 106115288719513) (lf 82472901722126) (lf 106115288719513) (lf 106115288719513)) (lf 1594336947366314084) (lf 3260743))) (node (node (node (lf 10134610055) (lf 6715425569931664982032) (lf 10134610055) (lf 10134610055)) (node (lf 1400875) (lf 1490998) (lf 1400875) (lf 1400875)) (node (lf 1026932878649892996) (lf 108862791794726) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 13503521126143666995246)) (node (node (lf 87420906365063) (lf 105563317338136) (lf 87420906365063) (lf 87420906365063)) (node (lf 3288719405) (lf 8707493781512778776584) (lf 3288719405) (lf 3288719405)) (node (lf 8707854107422429315212) (lf 101166210285606) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 134705544077493)) (node (node (lf 99516339658901) (lf 131951865233436) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702859460757) (lf 8559928838321111941132) (lf 134702859460757) (lf 134702859460757)) (node (lf 761939) (lf 127557308317776) (lf 761939) (lf 761939)) (lf 3490073)) (node (node (lf 10478164998020038557708) (lf 112161729380396) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1548467) (lf 91268994875406) (lf 1548467) (lf 1548467)) (lf 15638241445) (lf 3539297))) (node (node (node (lf 110511187370117) (lf 109960827043856) (lf 110511187370117) (lf 110511187370117)) (node (lf 90673421184014633310388236) (lf 116561118134336) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57729259987013) (lf 127555697705016) (lf 57729259987013) (lf 57729259987013)) (lf 7584211053)) (node (node (lf 44531361898505) (lf 139648178307096) (lf 44531361898505) (lf 44531361898505)) (node (lf 7583834161) (lf 108860778528776) (lf 7583834161) (lf 7583834161)) (node (lf 132506252353741) (lf 8560118009296671146032) (lf 132506252353741) (lf 132506252353741)) (lf 140204310421687)) (node (node (lf 30238650343447) (lf 98966650126366) (lf 30238650343447) (lf 30238650343447)) (node (lf 93696104730988573316399126) (lf 90169349013516) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 15101305045) (lf 3375405)) (node (node (lf 122058542669966) (lf 100067235512366) (lf 122058542669966) (lf 122058542669966)) (node (lf 12685058221) (lf 114359142055956) (lf 12685058221) (lf 12685058221)) (lf 15638257831) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 85771570872336) (lf 1204357) (lf 1204357)) (node (lf 127005338427527) (lf 131953073193006) (lf 127005338427527) (lf 127005338427527)) (node (lf 12819292319) (lf 134150485868566) (lf 12819292319) (lf 12819292319)) (lf 16040960235)) (node (node (lf 95117487743115) (lf 85772107743256) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707709976289488437388) (lf 131955086458956) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 936859236700815496) (lf 6494001601647080685604) (lf 936859236700815496) (lf 936859236700815496)) (lf 132507192074417)) (node (node (lf 792713258540826760) (lf 95667980976156) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 3691421747) (lf 7305703361494888349704) (lf 3691421747) (lf 3691421747)) (node (lf 64327135043605) (lf 8781713125362212110384) (lf 64327135043605) (lf 64327135043605)) (lf 140204243140798)) (node (node (lf 6715326495144419672198) (lf 131951999451166) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3825655861) (lf 8707800028486463782924) (lf 3825655861) (lf 3825655861)) (lf 1843297) (lf 3473723))) (node (node (node (lf 13221666949) (lf 94567664025616) (lf 13221666949) (lf 13221666949)) (node (lf 3825606693) (lf 9371900851529957670964) (lf 3825606693) (lf 3825606693)) (node (lf 106115624272048) (lf 96768029491236) (lf 106115624272048) (lf 106115624272048)) (lf 132507057627309)) (node (node (lf 7526974222789667537028) (lf 7084333434206809341976) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 131403519221903) (lf 2080894) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306155323595) (lf 127554355527716) (lf 130306155323595) (lf 130306155323595)) (lf 16577880243)) (node (node (lf 29139004497941) (lf 9371846795140289593372) (lf 29139004497941) (lf 29139004497941)) (node (lf 93091568025198314593337364) (lf 108860778528776) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426780905495) (lf 114362363281476) (lf 65426780905495) (lf 65426780905495)) (lf 3547567)) (node (node (lf 101715094462613) (lf 98967589650476) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953526453) (lf 101164599672846) (lf 12953526453) (lf 12953526453)) (lf 1925351) (lf 3359063))) (node (node (node (lf 13355901063) (lf 7822230214356251344912) (lf 13355901063) (lf 13355901063)) (node (lf 15772000427) (lf 131953610063926) (lf 15772000427) (lf 15772000427)) (node (lf 1468229558448218118) (lf 101166881374256) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 132507192058031)) (node (node (lf 96217938911367) (lf 7822320290746845429784) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362477615) (lf 6493893499862860808200) (lf 4362477615) (lf 4362477615)) (node (lf 62127843418185) (lf 8707745999584586399782) (lf 62127843418185) (lf 62127843418185)) (lf 13798732086116386390070)) (node (node (lf 117110136316053) (lf 7084324430306089467934) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857885867424759956) (lf 8781325796003048243212) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810635) (lf 8781695128555888640080) (lf 1810635) (lf 1810635)) (lf 3473693)) (node (node (lf 120956816359564) (lf 131952938975276) (lf 120956816359564) (lf 120956816359564)) (node (lf 1466539) (lf 101164599672846) (lf 1466539) (lf 1466539)) (lf 16443547845) (lf 3195245))) (node (node (node (lf 900799099506311300) (lf 112159850332176) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318390292621) (lf 9372026958916594040896) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729259986953) (lf 127556503011396) (lf 57729259986953) (lf 57729259986953)) (lf 62129856913457)) (node (node (lf 44533509398541) (lf 6715326497336932417564) (lf 44533509398541) (lf 44533509398541)) (node (lf 97318524526737) (lf 129751499767816) (lf 97318524526737) (lf 97318524526737)) (node (lf 123709085524113) (lf 107763951239216) (lf 123709085524113) (lf 123709085524113)) (lf 9372058511608756486326)) (node (node (lf 87421443301523) (lf 8855256897381701435422) (lf 87421443301523) (lf 87421443301523)) (node (lf 105015777091735) (lf 9076536751577721241612) (lf 105015777091735) (lf 105015777091735)) (lf 14832803997) (lf 3506477)) (node (node (lf 29140078338053) (lf 8855301942174068244526) (lf 29140078338053) (lf 29140078338053)) (node (lf 1564735) (lf 6494001592850987663380) (lf 1564735) (lf 1564735)) (lf 16577781959) (lf 3383707)))) (node (node (node (node (lf 80273610948740) (lf 6346391609265000529936) (lf 80273610948740) (lf 80273610948740)) (node (lf 126456052375686) (lf 105565196386356) (lf 126456052375686) (lf 126456052375686)) (node (lf 17114325151) (lf 6494001593950499291158) (lf 17114325151) (lf 17114325151)) (lf 1071986469458493610)) (node (node (lf 112711552835723) (lf 6715326495137909162008) (lf 112711552835723) (lf 112711552835723)) (node (lf 61026184060943) (lf 117661435084876) (lf 61026184060943) (lf 61026184060943)) (node (lf 1044949476249731208) (lf 8707610890496253411364) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 132506789224625)) (node (node (lf 936845489248256136) (lf 98966515908636) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12148170899) (lf 8707655911099364409352) (lf 12148170899) (lf 12148170899)) (node (lf 134704470319301) (lf 114361557975096) (lf 134704470319301) (lf 134704470319301)) (lf 8523751489)) (node (node (lf 7896026205551489900678) (lf 116558836432926) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3825655833) (lf 8707908114877520871436) (lf 3825655833) (lf 3825655833)) (lf 123709958095056) (lf 3440961))) (node (node (node (lf 4764803079) (lf 9371720687753653223440) (lf 4764803079) (lf 4764803079)) (node (lf 7046897701) (lf 7527136373262611120182) (lf 7046897701) (lf 7046897701)) (node (lf 11953940565910847266820) (lf 114360215797796) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 8855504637150434525356)) (node (node (lf 7527046286980976582788) (lf 7379508360984463310872) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 131404458745999) (lf 139652339056726) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306155323533) (lf 8707908128071660404772) (lf 130306155323533) (lf 130306155323533)) (lf 1675403390463148084)) (node (node (lf 46732801187861) (lf 9371864809538799108124) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702322573461) (lf 127552476479496) (lf 134702322573461) (lf 134702322573461)) (node (lf 118211661586583) (lf 130855037943876) (lf 118211661586583) (lf 118211661586583)) (lf 3408145)) (node (node (lf 84122707067016) (lf 100067101294636) (lf 84122707067016) (lf 84122707067016)) (node (lf 516157) (lf 129751902421006) (lf 516157) (lf 516157)) (lf 1876069) (lf 3391835))) (node (node (node (lf 1677860873) (lf 7527091316375616405520) (lf 1677860873) (lf 1677860873)) (node (lf 1053937981860438154) (lf 109964048269376) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 127008023044231) (lf 1441840) (lf 127008023044231) (lf 127008023044231)) (lf 1144046262788374758)) (node (node (lf 783713206245908618) (lf 131951596797976) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 62126769446959) (lf 81372987424776) (lf 62126769446959) (lf 62126769446959)) (node (lf 62127843418129) (lf 127554489745446) (lf 62127843418129) (lf 62127843418129)) (lf 16577880279)) (node (node (lf 117110136283269) (lf 6715398556030482104350) (lf 117110136283269) (lf 117110136283269)) (node (lf 1499191) (lf 96766418878476) (lf 1499191) (lf 1499191)) (node (lf 122060556353738) (lf 130857722298476) (lf 122060556353738) (lf 122060556353738)) (lf 3408159)) (node (node (lf 1302559) (lf 9371900847131911159852) (lf 1302559) (lf 1302559)) (node (lf 4362575917) (lf 114358739402766) (lf 4362575917) (lf 4362575917)) (lf 1892455) (lf 3482023))) (node (node (node (lf 1006739467) (lf 1179664) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577765) (lf 9371864833728054919240) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729796874249) (lf 127556637229126) (lf 57729796874249) (lf 57729796874249)) (lf 62129722695729)) (node (node (lf 10035389090457605750792) (lf 86871887822876) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 132503030849681) (lf 6789140484234552836104) (lf 132503030849681) (lf 132503030849681)) (node (lf 1080978823225868432) (lf 8781541988576371720240) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 16443580601)) (node (node (lf 100615985504407) (lf 7527136360068471586846) (lf 100615985504407) (lf 100615985504407)) (node (lf 100617327796375) (lf 7674638245168773726220) (lf 100617327796375) (lf 100617327796375)) (lf 6510338135) (lf 3506479)) (node (node (lf 125905692565637) (lf 109962840309806) (lf 125905692565637) (lf 125905692565637)) (node (lf 8523358271) (lf 114359142055956) (lf 8523358271) (lf 8523358271)) (lf 1908841) (lf 3244417)))) (node (node (node (node (lf 9463472261) (lf 86871082516496) (lf 9463472261) (lf 9463472261)) (node (lf 2617548809) (lf 7822320306140008218676) (lf 2617548809) (lf 2617548809)) (node (lf 4362543153) (lf 96767089967126) (lf 4362543153) (lf 4362543153)) (lf 110016382146554406048989228)) (node (node (lf 95118293082253) (lf 86871619387416) (lf 95118293082253) (lf 95118293082253)) (node (lf 91277957880799342247591950) (lf 1736788) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 128656552321162) (lf 8707655926492527198244) (lf 128656552321162) (lf 128656552321162)) (lf 1085498367919390896)) (node (node (lf 12013707411) (lf 100066027552796) (lf 12013707411) (lf 12013707411)) (node (lf 1089971177462849682) (lf 8560117987306438590472) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 134704470204565) (lf 129754720993336) (lf 134704470204565) (lf 134704470204565)) (lf 3195139)) (node (node (lf 31337759301653) (lf 139648580960286) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362543129) (lf 8781316789903305113614) (lf 4362543129) (lf 4362543129)) (lf 15101296848) (lf 3547567))) (node (node (node (lf 9597689991) (lf 95667175669776) (lf 9597689991) (lf 9597689991)) (node (lf 7046832137) (lf 7896107283534492270646) (lf 7046832137) (lf 7046832137)) (node (lf 125908377247941) (lf 130852890460196) (lf 125908377247941) (lf 125908377247941)) (lf 1957999)) (node (node (lf 25840603750407) (lf 7084369463003828371480) (lf 25840603750407) (lf 25840603750407)) (node (lf 8781505959783715651726) (lf 76974940848136) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854109071898132676) (lf 96768163708966) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16443662517)) (node (node (lf 99516339626131) (lf 139648446742556) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702591025317) (lf 135249057988616) (lf 134702591025317) (lf 134702591025317)) (node (lf 999917328870719638) (lf 127556637229126) (lf 999917328870719638) (lf 999917328870719638)) (lf 3522833)) (node (node (lf 101165338624136) (lf 105564659515436) (lf 101165338624136) (lf 101165338624136)) (node (lf 516139) (lf 6789140487533087719438) (lf 516139) (lf 516139)) (lf 7852564549) (lf 3440993))) (node (node (node (lf 84122371432583) (lf 105562780467216) (lf 84122371432583) (lf 84122371432583)) (node (lf 59926672416781) (lf 123158187999296) (lf 59926672416781) (lf 59926672416781)) (node (lf 1035945575462789254) (lf 107764488110136) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 1144046262788341934)) (node (node (lf 9346855575561) (lf 116558433779736) (lf 9346855575561) (lf 9346855575561)) (node (lf 7583703085) (lf 91268592222216) (lf 7583703085) (lf 7583703085)) (node (lf 62128917192721) (lf 8707908129171172032550) (lf 62128917192721) (lf 62128917192721)) (lf 17114783927)) (node (node (lf 7822230218758660702340) (lf 95668115193886) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93696104730989123407855654) (lf 127552744914956) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 6510321693) (lf 3260709)) (node (node (lf 10551960982613777367054) (lf 98967723868206) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4094009373) (lf 82473304375316) (lf 4094009373) (lf 4094009373)) (lf 6912794663) (lf 3228023))) (node (node (node (lf 13624270987) (lf 123154966773776) (lf 13624270987) (lf 13624270987)) (node (lf 103915460010125) (lf 139651399532616) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107132035271) (lf 1900648) (lf 128107132035271) (lf 128107132035271)) (lf 7584161873)) (node (node (lf 114908697059469) (lf 6715389547731715719196) (lf 114908697059469) (lf 114908697059469)) (node (lf 132504104607889) (lf 6494001586253917896712) (lf 132504104607889) (lf 132504104607889)) (node (lf 5839167571) (lf 8781587024572645507120) (lf 5839167571) (lf 5839167571)) (lf 135256306679992)) (node (node (lf 118209782161559) (lf 7896107270340352737310) (lf 118209782161559) (lf 118209782161559)) (node (lf 7010591510958326464662) (lf 101164465455116) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6376054815) (lf 3408183)) (node (node (lf 125355869642884) (lf 116559910174766) (lf 125355869642884) (lf 125355869642884)) (node (lf 4228243487) (lf 91269531746326) (lf 4228243487) (lf 4228243487)) (lf 132506789404873) (lf 83572547584016))))) (node (node (node (node (node (lf 1161938600137375748) (lf 6641530507245635469328) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 10847144912193109417990) (lf 116559910174766) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12953575583) (lf 127553416003606) (lf 12953575583) (lf 12953575583)) (lf 16175145161)) (node (node (lf 42334217707533) (lf 6420169582758764707864) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707655931444491223180) (lf 131954818023496) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128106595131529) (lf 130857453863016) (lf 128106595131529) (lf 128106595131529)) (lf 132507192107217)) (node (node (lf 114908697043081) (lf 6641611578635998052380) (lf 114908697043081) (lf 114908697043081)) (node (lf 1080969475564880016) (lf 8707610875103090622472) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14430134419) (lf 8707908134668730171440) (lf 14430134419) (lf 14430134419)) (lf 14093884494345342271550)) (node (node (lf 118208171532423) (lf 112160789856286) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076653868811560468630) (lf 108861046964236) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 17114587351) (lf 3359035))) (node (node (node (lf 11074117765) (lf 6641602564839673528336) (lf 11074117765) (lf 11074117765)) (node (lf 3825524745) (lf 1474612) (lf 3825524745) (lf 3825524745)) (node (lf 869299194305118384) (lf 134150485868566) (lf 869299194305118384) (lf 869299194305118384)) (lf 130307900154029)) (node (node (lf 112711552835717) (lf 8855211858086892765208) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318524477583) (lf 131956428636256) (lf 97318524477583) (lf 97318524477583)) (node (lf 59928820162573) (lf 9076626836764408348708) (lf 59928820162573) (lf 59928820162573)) (lf 16577896691)) (node (node (lf 1220629) (lf 7822320292945868685340) (lf 1220629) (lf 1220629)) (node (lf 64324987297813) (lf 8560172030501967134728) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002017000365523092) (lf 7674737355146901635140) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3449251)) (node (node (lf 1261038683667218440) (lf 9371729710346070769708) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12953526455) (lf 90169483231246) (lf 12953526455) (lf 12953526455)) (lf 1892581) (lf 3391829))) (node (node (node (lf 11208351879) (lf 7084360451406527102992) (lf 11208351879) (lf 11208351879)) (node (lf 3154485291) (lf 139650191573046) (lf 3154485291) (lf 3154485291)) (node (lf 1026937276696404100) (lf 1359910) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 140203907735787)) (node (node (lf 96216999387271) (lf 8855301930079440338968) (lf 96216999387271) (lf 96216999387271)) (node (lf 35737416622125) (lf 78074452492296) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707854109071898083468) (lf 8560118003799113007142) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1103514964915290292)) (node (node (lf 117108525703317) (lf 139648446742556) (lf 117108525703317) (lf 117108525703317)) (node (lf 134702322458773) (lf 5534689831825006821388) (lf 134702322458773) (lf 134702322458773)) (node (lf 1558297154291384394) (lf 129756331606096) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 3375389)) (node (node (lf 103914386137229) (lf 112161729380396) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548459) (lf 8560036925811680657422) (lf 1548459) (lf 1548459)) (lf 16443613413) (lf 3309923))) (node (node (node (lf 110511187435657) (lf 109960827043856) (lf 110511187435657) (lf 110511187435657)) (node (lf 90673421238059478307651596) (lf 117660629778496) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 40136939708425) (lf 108864805060676) (lf 40136939708425) (lf 40136939708425)) (lf 62129856946225)) (node (node (lf 44533509398543) (lf 6346391615862070296604) (lf 44533509398543) (lf 44533509398543)) (node (lf 7583703057) (lf 114358336749576) (lf 7583703057) (lf 7583703057)) (node (lf 123709085556881) (lf 8707691961886615994416) (lf 123709085556881) (lf 123709085556881)) (lf 135805995245751)) (node (node (lf 47830836387863) (lf 9371756724247253647390) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107957927) (lf 8560027917512914272268) (lf 101717107957927) (lf 101717107957927)) (lf 15101305037) (lf 3391789)) (node (node (lf 999903581552427150) (lf 9371765740242601426990) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12685058205) (lf 1212436) (lf 12685058205) (lf 12685058205)) (lf 16577847527) (lf 3219847)))) (node (node (node (node (lf 1138823) (lf 7822122127965194256400) (lf 1138823) (lf 1138823)) (node (lf 100067236438150) (lf 139649654702126) (lf 100067236438150) (lf 100067236438150)) (node (lf 17114325175) (lf 6493992586751244533782) (lf 17114325175) (lf 17114325175)) (lf 15906726059)) (node (node (lf 112709673787531) (lf 85772107743256) (lf 112709673787531) (lf 112709673787531)) (node (lf 1433647) (lf 1671244) (lf 1433647) (lf 1433647)) (node (lf 8560226109437932765320) (lf 6789149506826970382372) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 132507191877809)) (node (node (lf 936828446616682632) (lf 9371729701549977747484) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 3557187603) (lf 7674638242969750470664) (lf 3557187603) (lf 3557187603)) (node (lf 12544308438262509879364) (lf 9003074054247129382960) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 140203706269886)) (node (node (lf 7895918115861830975622) (lf 1294366) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339772813337) (lf 127552744914956) (lf 31339772813337) (lf 31339772813337)) (lf 6510321745) (lf 3506491))) (node (node (node (lf 13221798021) (lf 7822194185559232315408) (lf 13221798021) (lf 13221798021)) (node (lf 3288637449) (lf 117659824472116) (lf 3288637449) (lf 3288637449)) (node (lf 106115490054320) (lf 101166076067876) (lf 106115490054320) (lf 106115490054320)) (lf 130307497500845)) (node (node (lf 7527046280383705464964) (lf 95667712540696) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131403384971431) (lf 131955623329876) (lf 131403384971431) (lf 131403384971431)) (node (lf 112713566560397) (lf 129753378816036) (lf 112713566560397) (lf 112713566560397)) (lf 16309182643)) (node (node (lf 46731190542357) (lf 112160655638556) (lf 46731190542357) (lf 46731190542357)) (node (lf 101716973740181) (lf 8560181037701221892104) (lf 101716973740181) (lf 101716973740181)) (node (lf 12617996332616565440534) (lf 8560226106682844512324) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3211535)) (node (node (lf 101715094462601) (lf 9371756731943835041836) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416622745) (lf 114358739402766) (lf 12416622745) (lf 12416622745)) (lf 1990887) (lf 3424599))) (node (node (node (lf 13356032135) (lf 98965710602256) (lf 13356032135) (lf 13356032135)) (node (lf 11745452171) (lf 9372026953419035902006) (lf 11745452171) (lf 11745452171)) (node (lf 12027736550504451858438) (lf 107763951239216) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 140203907735727)) (node (node (lf 6420178585566483398790) (lf 109961363914776) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3288719377) (lf 6789041405042750504968) (lf 3288719377) (lf 3288719377)) (node (lf 44535388905489) (lf 108862791794726) (lf 44535388905489) (lf 44535388905489)) (lf 13798732086116386258998)) (node (node (lf 99516339626117) (lf 7527046288075924013086) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002839869819446395028) (lf 9076473701182937939980) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1827027) (lf 8781713142954398154832) (lf 1827027) (lf 1827027)) (lf 3490077)) (node (node (lf 120958896808084) (lf 1409068) (lf 120958896808084) (lf 120958896808084)) (node (lf 104466222563498) (lf 8560117990604973473806) (lf 104466222563498) (lf 104466222563498)) (lf 16443547813) (lf 3244397))) (node (node (node (lf 900803497552822404) (lf 9371864802941729341456) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 130303739125925) (lf 139650862661696) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729796874309) (lf 129755526299716) (lf 57729796874309) (lf 57729796874309)) (lf 7584210993)) (node (node (lf 44533509398537) (lf 7084261378811794538524) (lf 44533509398537) (lf 44533509398537)) (node (lf 132503030849709) (lf 130851011411976) (lf 132503030849709) (lf 132503030849709)) (node (lf 132505178546321) (lf 8560172052492199690288) (lf 132505178546321) (lf 132505178546321)) (lf 16577896681)) (node (node (lf 100615582834835) (lf 100066161770526) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107859607) (lf 6494001588452941152268) (lf 101717107859607) (lf 101717107859607)) (lf 14832738461) (lf 3359023)) (node (node (lf 10773348927599370608644) (lf 105564793733166) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 4362592311) (lf 8707655917696434176020) (lf 4362592311) (lf 4362592311)) (lf 16577781927) (lf 3441023)))) (node (node (node (node (lf 1409359877) (lf 6420178585559972954128) (lf 1409359877) (lf 1409359877)) (node (lf 1035927981531652230) (lf 8855301945472603127860) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 9371810785588483047582) (lf 6789149499130388987926) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 1941613)) (node (node (lf 86321394720901) (lf 7084261376612771282968) (lf 86321394720901) (lf 86321394720901)) (node (lf 61026049777679) (lf 131955086458956) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772262603) (lf 6789194542823244169252) (lf 15772262603) (lf 15772262603)) (lf 1085498367919587536)) (node (node (lf 936845489248239752) (lf 7084369465202851627036) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 16308936883) (lf 8781442887394336833544) (lf 16308936883) (lf 16308936883)) (node (lf 117112149942421) (lf 8560226100085774745656) (lf 117112149942421) (lf 117112149942421)) (lf 8523620417)) (node (node (lf 7896026205551422750854) (lf 117658348077086) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362543157) (lf 8781713105571002810380) (lf 4362543157) (lf 4362543157)) (lf 15101313244) (lf 3473729))) (node (node (node (lf 1543626759) (lf 6715398548333900709904) (lf 1543626759) (lf 1543626759)) (node (lf 7046733833) (lf 105565330604086) (lf 7046733833) (lf 7046733833)) (node (lf 117111747322053) (lf 1343524) (lf 117111747322053) (lf 117111747322053)) (lf 1080994218401956012)) (node (node (lf 1171471) (lf 7527082313574408159256) (lf 1171471) (lf 1171471)) (node (lf 7010555477762724118670) (lf 131956428636256) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306960629957) (lf 8781695104366632828964) (lf 130306960629957) (lf 130306960629957)) (lf 13724904574675183108148)) (node (node (lf 86321931657363) (lf 116558702215196) (lf 86321931657363) (lf 86321931657363)) (node (lf 103916265447589) (lf 129751499767816) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804653068487) (lf 8707908145663846449220) (lf 135804653068487) (lf 135804653068487)) (lf 3440913)) (node (node (lf 101165338640532) (lf 100067101294636) (lf 101165338640532) (lf 101165338640532)) (node (lf 499763) (lf 130851414065166) (lf 499763) (lf 499763)) (lf 7315726437) (lf 3318163))) (node (node (node (lf 40133852274697) (lf 100065222246416) (lf 40133852274697) (lf 40133852274697)) (node (lf 1417261) (lf 112163071557696) (lf 1417261) (lf 1417261)) (node (lf 126458200129735) (lf 127555160834096) (lf 126458200129735) (lf 126458200129735)) (lf 9372026984762366017710)) (node (node (lf 783713206245908614) (lf 1245208) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 62125695688721) (lf 82472499068936) (lf 62125695688721) (lf 62125695688721)) (node (lf 62128917192777) (lf 129753513033766) (lf 62128917192777) (lf 62128917192777)) (lf 16577880247)) (node (node (lf 6641530511650192507012) (lf 7084333437505344225310) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339772796967) (lf 101164465455116) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810525) (lf 8781713156148537688168) (lf 1810525) (lf 1810525)) (lf 3440927)) (node (node (lf 1288081172555022350) (lf 117659287601196) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 4362575901) (lf 130851414065166) (lf 4362575901) (lf 4362575901)) (lf 7449944167) (lf 3228021))) (node (node (node (lf 9597722763) (lf 139647641436176) (lf 9597722763) (lf 9597722763)) (node (lf 103915728511117) (lf 116561655005256) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912455614661) (lf 1704016) (lf 114912455614661) (lf 114912455614661)) (lf 7584194641)) (node (node (lf 10035389090457605734408) (lf 7822131141761518780444) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 106114751766673) (lf 90169080578056) (lf 106114751766673) (lf 106114751766673)) (node (lf 1080987069898653840) (lf 114361021104176) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 16510779624)) (node (node (lf 118208171548823) (lf 105563719991326) (lf 118208171548823) (lf 118208171548823)) (node (lf 135801968418967) (lf 96766418878476) (lf 135801968418967) (lf 135801968418967)) (lf 8523620447) (lf 3391797)) (node (node (lf 125906229436549) (lf 112161863598126) (lf 125906229436549) (lf 125906229436549)) (node (lf 4228309039) (lf 130851816718356) (lf 4228309039) (lf 4228309039)) (lf 7584161865) (lf 5756068777307456864272)))) (node (node (node (node (lf 10000343173) (lf 7822131135164449013776) (lf 10000343173) (lf 10000343173)) (node (lf 7046750245) (lf 109963242962996) (lf 7046750245) (lf 7046750245)) (node (lf 11806208975238779568176) (lf 101165136543766) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 13429734148749316948012)) (node (node (lf 112710479126669) (lf 6420241640352802766872) (lf 112710479126669) (lf 112710479126669)) (node (lf 91277957943850287122169870) (lf 139652204838996) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1679437) (lf 101166076067876) (lf 1679437) (lf 1679437)) (lf 1085498367650955440)) (node (node (lf 14161191059) (lf 9371765730346996776988) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 8707691939896383438856) (lf 1482805) (lf 1482805)) (node (lf 1098999269653364932) (lf 130854232637496) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3219847)) (node (node (lf 31337759301641) (lf 7084333445201925619756) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115288719541) (lf 82472901722126) (lf 106115288719541) (lf 106115288719541)) (lf 876645) (lf 3293509))) (node (node (node (lf 10134560903) (lf 8855220860888101011472) (lf 10134560903) (lf 10134560903)) (node (lf 7046897673) (lf 109963377180726) (lf 7046897673) (lf 7046897673)) (node (lf 117111747289221) (lf 96768163708966) (lf 117111747289221) (lf 117111747289221)) (lf 69826572574767)) (node (node (lf 9961448974183116652550) (lf 7527091320773662916632) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8781505959783715618958) (lf 6124949611188743929864) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8117504253868195217548) (lf 8560081975002093977638) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16443547861)) (node (node (lf 117108525670547) (lf 8855392004271011168284) (lf 117108525670547) (lf 117108525670547)) (node (lf 134702591025301) (lf 8707908112678497615880) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108007568553951382) (lf 129755660517446) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3375385)) (node (node (lf 1279072873654419468) (lf 8855301941074556616748) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 417835) (lf 90169483231246) (lf 417835) (lf 417835)) (lf 15906709733) (lf 3473761))) (node (node (node (lf 110511187370119) (lf 8855301925681393827856) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926403915789) (lf 131954281152576) (lf 59926403915789) (lf 59926403915789)) (node (lf 126458200121478) (lf 108863999754296) (lf 126458200121478) (lf 126458200121478)) (lf 1144045712696983726)) (node (node (lf 26939175854093) (lf 117657945423896) (lf 26939175854093) (lf 26939175854093)) (node (lf 35737416605713) (lf 96766150443016) (lf 35737416605713) (lf 35737416605713)) (node (lf 123709085556937) (lf 8781713119864653971494) (lf 123709085556937) (lf 123709085556937)) (lf 16577781975)) (node (node (lf 7822230220957683957892) (lf 6715425577628246376478) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730989123407855638) (lf 129751768203276) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6241820749) (lf 3211559)) (node (node (lf 104464276177038) (lf 7084369475098456277038) (lf 104464276177038) (lf 104464276177038)) (node (lf 12953559221) (lf 82473304375316) (lf 12953559221) (lf 12953559221)) (lf 16040927463) (lf 3252619))) (node (node (node (lf 909820592747806859) (lf 131951059927056) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 130304812884133) (lf 8855392028460266979400) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912455614601) (lf 1933420) (lf 114912455614601) (lf 114912455614601)) (lf 7584161841)) (node (node (lf 97316511015049) (lf 94568469331996) (lf 97316511015049) (lf 97316511015049)) (node (lf 864788446912544912) (lf 6789149491433807593480) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14430150867) (lf 127555160834096) (lf 14430150867) (lf 14430150867)) (lf 16510681272)) (node (node (lf 100615985488019) (lf 8855337962174994251806) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651925158) (lf 8560117989505461846028) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 8523603999) (lf 3424567)) (node (node (lf 125356406513796) (lf 117659421818926) (lf 125356406513796) (lf 125356406513796)) (node (lf 8523341871) (lf 96767089967126) (lf 8523341871) (lf 8523341871)) (lf 15638257865) (lf 7822104113566684741648))))) (node (node (node (node (node (lf 1106053) (lf 6715317483540607893520) (lf 1106053) (lf 1106053)) (node (lf 100617059360903) (lf 8855401021365870575662) (lf 100617059360903) (lf 100617059360903)) (node (lf 17114341567) (lf 129752439291926) (lf 17114341567) (lf 17114341567)) (lf 1080992019110461640)) (node (node (lf 42334217805837) (lf 6715317487938654404632) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488486540) (lf 139651399532616) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128107132035209) (lf 130857722298476) (lf 128107132035209) (lf 128107132035209)) (lf 132507192107185)) (node (node (lf 114910844559501) (lf 6715398554930970476572) (lf 114910844559501) (lf 114910844559501)) (node (lf 1080969475564863632) (lf 6789194527430081380360) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1089988771796639890) (lf 8781695110963702595632) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 140204243271902)) (node (node (lf 118209782210711) (lf 116558836432926) (lf 118209782210711) (lf 118209782210711)) (node (lf 1515577) (lf 8560181039900245147660) (lf 1515577) (lf 1515577)) (lf 14967038111) (lf 3391803))) (node (node (node (lf 13221601413) (lf 6715389541134645952528) (lf 13221601413) (lf 13221601413)) (node (lf 7046897703) (lf 139650057355316) (lf 7046897703) (lf 7046897703)) (node (lf 106115624304824) (lf 8707908120375079010326) (lf 106115624304824) (lf 106115624304824)) (lf 132507057823949)) (node (node (lf 112711552966797) (lf 94568200896536) (lf 112711552966797) (lf 112711552966797)) (node (lf 131403519221927) (lf 1835104) (lf 131403519221927) (lf 131403519221927)) (node (lf 59928551661581) (lf 107763145932836) (lf 59928551661581) (lf 59928551661581)) (lf 16443662515)) (node (node (lf 46730922074131) (lf 8855337961075482624028) (lf 46730922074131) (lf 46730922074131)) (node (lf 93089501971846011145191444) (lf 8707745983091911983112) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1098999269653250196) (lf 108864805060676) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3482023)) (node (node (lf 1261038683667202056) (lf 98967589650476) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 12416639129) (lf 91268994875406) (lf 12416639129) (lf 12416639129)) (lf 1925349) (lf 3424597))) (node (node (node (lf 13355835527) (lf 7527082309176361648144) (lf 13355835527) (lf 13355835527)) (node (lf 11745468587) (lf 116560447045686) (lf 11745468587) (lf 11745468587)) (node (lf 1026937276964839556) (lf 127554489745446) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 132507192090799)) (node (node (lf 96217938927759) (lf 105563317338136) (lf 96217938927759) (lf 96217938927759)) (node (lf 26941189365777) (lf 6051171642093026263048) (lf 26941189365777) (lf 26941189365777)) (node (lf 1712209) (lf 8707691956389057855526) (lf 1712209) (lf 1712209)) (lf 2023543)) (node (node (lf 99516071190661) (lf 6641602572536254922782) (lf 99516071190661) (lf 99516071190661)) (node (lf 6936804533563976614036) (lf 81373255860236) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1827037) (lf 130855843250256) (lf 1827037) (lf 1827037)) (lf 3391773)) (node (node (lf 121508719730837) (lf 9371864818334892130348) (lf 121508719730837) (lf 121508719730837)) (node (lf 1564851) (lf 96766553096206) (lf 1564851) (lf 1564851)) (lf 15906676933) (lf 3178857))) (node (node (node (lf 684626317392527492) (lf 9371846788543219826704) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 90673421238059478307602444) (lf 123158187999296) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729796874311) (lf 114362363281476) (lf 57729796874311) (lf 57729796874311)) (lf 7584211049)) (node (node (lf 26939175837705) (lf 6420178592157042720796) (lf 26939175837705) (lf 26939175837705)) (node (lf 62126769446929) (lf 1114120) (lf 62126769446929) (lf 62126769446929)) (node (lf 132505178579089) (lf 8781478938181588418608) (lf 132505178579089) (lf 132505178579089)) (lf 140204310323383)) (node (node (lf 47832447000599) (lf 7379517371482252951582) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107957911) (lf 8707601870102859120652) (lf 101717107957911) (lf 101717107957911)) (lf 15101304989) (lf 3440941)) (node (node (lf 1351717) (lf 105564793733166) (lf 1351717) (lf 1351717)) (node (lf 12684992669) (lf 6493992585651732906004) (lf 12684992669) (lf 12684992669)) (lf 16040911047) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 85771570872336) (lf 1204359) (lf 1204359)) (node (lf 126456052433063) (lf 100067638165556) (lf 126456052433063) (lf 126456052433063)) (node (lf 12819226783) (lf 90170020102166) (lf 12819226783) (lf 12819226783)) (lf 16040943819)) (node (node (lf 95118293049483) (lf 6346391613663047041048) (lf 95118293049483) (lf 95118293049483)) (node (lf 26941189316623) (lf 139651667968076) (lf 26941189316623) (lf 26941189316623)) (node (lf 1044945627757707400) (lf 91270471270436) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 132507057856721)) (node (node (lf 7674638247921714299016) (lf 7379508363183486566428) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 7717953587) (lf 96766150443016) (lf 7717953587) (lf 7717953587)) (node (lf 12544200348022960848916) (lf 107764488110136) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 1148553160883421374)) (node (node (lf 7896026205551489900690) (lf 139648580960286) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4362543159) (lf 129751768203276) (lf 4362543159) (lf 4362543159)) (lf 1585320401457348688) (lf 3375425))) (node (node (node (lf 7231862348606289805445) (lf 8855211853688846254096) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7046832165) (lf 131953475846196) (lf 7046832165) (lf 7046832165)) (node (lf 1613893) (lf 107763145932836) (lf 1613893) (lf 1613893)) (lf 1080994218402152652)) (node (node (lf 7527046286980976582794) (lf 95667712540696) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 131403384971407) (lf 139652204838996) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306155323589) (lf 130852890460196) (lf 130306155323589) (lf 130306155323589)) (lf 1108019665060905138)) (node (node (lf 46732801155093) (lf 8855355975473992138780) (lf 46732801155093) (lf 46732801155093)) (node (lf 99517816152213) (lf 114358336749576) (lf 99517816152213) (lf 99517816152213)) (node (lf 12618104422856248672278) (lf 127556503011396) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3244303)) (node (node (lf 101715094446217) (lf 7084369473998944649260) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526425) (lf 1163278) (lf 12953526425) (lf 12953526425)) (lf 1990891) (lf 3473751))) (node (node (node (lf 1122313) (lf 9371756716550672252944) (lf 1122313) (lf 1122313)) (node (lf 15772016811) (lf 139650191573046) (lf 15772016811) (lf 15772016811)) (node (lf 127008023060679) (lf 108863462883376) (lf 127008023060679) (lf 127008023060679)) (lf 140203773485231)) (node (node (lf 711647915559436422) (lf 112160387203096) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 7583703087) (lf 78074452492296) (lf 7583703087) (lf 7583703087)) (node (lf 62128917192781) (lf 114360350015526) (lf 62128917192781) (lf 62128917192781)) (lf 13798732086115580952630)) (node (node (lf 117108525670533) (lf 94568603549726) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857884217955877012) (lf 90169349013516) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827019) (lf 129757942218856) (lf 1827019) (lf 1827019)) (lf 3522845)) (node (node (lf 120958896808076) (lf 139649520484396) (lf 120958896808076) (lf 120958896808076)) (node (lf 1548349) (lf 107761669537806) (lf 1548349) (lf 1548349)) (lf 15369543845) (lf 3162479))) (node (node (node (lf 900803498022609030) (lf 116557896908816) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 103915728511141) (lf 112163608428616) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535120437257) (lf 130855037943876) (lf 44535120437257) (lf 44535120437257)) (lf 62129856716849)) (node (node (lf 10035244958226898321416) (lf 7379409283991684235292) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 106114751783057) (lf 6125057697579801018376) (lf 106114751783057) (lf 106114751783057)) (node (lf 132506252353681) (lf 8781532981377116962864) (lf 132506252353681) (lf 132506252353681)) (lf 16577896633)) (node (node (lf 118207768879251) (lf 9371765731446508404766) (lf 118207768879251) (lf 118207768879251)) (node (lf 135802102669479) (lf 6789149493632830849036) (lf 135802102669479) (lf 135802102669479)) (lf 1008927826794610844) (lf 3408175)) (node (node (lf 99517413499013) (lf 9371810776238875213870) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592303) (lf 8781442893991406600212) (lf 4362592303) (lf 4362592303)) (lf 15503777959) (lf 3473791)))) (node (node (node (node (lf 4630683653) (lf 6641539514444890226704) (lf 4630683653) (lf 4630683653)) (node (lf 3288653861) (lf 105565196386356) (lf 3288653861) (lf 3288653861)) (node (lf 1581121) (lf 91269531746326) (lf 1581121) (lf 1581121)) (lf 62129722466349)) (node (node (lf 95117487743109) (lf 7526983234382605828120) (lf 95117487743109) (lf 95117487743109)) (node (lf 91276186993368266130636814) (lf 139651667968076) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 13758980235) (lf 96768029491236) (lf 13758980235) (lf 13758980235)) (lf 1085498367919587504)) (node (node (lf 1543675923) (lf 7527091322972686172188) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 7674674271766769500168) (lf 12282388627) (lf 12282388627)) (node (lf 134705007206597) (lf 8781587028970692018232) (lf 134705007206597) (lf 134705007206597)) (lf 7584096321)) (node (node (lf 1253401) (lf 9371909846634584522782) (lf 1253401) (lf 1253401)) (node (lf 35737953542169) (lf 5534689832924518449166) (lf 35737953542169) (lf 35737953542169)) (lf 123709958095056) (lf 3506497))) (node (node (node (lf 4764852231) (lf 7084333429808762830864) (lf 4764852231) (lf 4764852231)) (node (lf 3825606665) (lf 8855301946572114755638) (lf 3825606665) (lf 3825606665)) (node (lf 125907840344261) (lf 127554355527716) (lf 125907840344261) (lf 125907840344261)) (lf 1067481769849749676)) (node (node (lf 25840603766799) (lf 98966247473176) (lf 25840603766799) (lf 25840603766799)) (node (lf 8781505959783715651750) (lf 139653010145376) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121509793800333) (lf 6789194543922755797030) (lf 121509793800333) (lf 121509793800333)) (lf 1675403389523623988)) (node (node (lf 99516071190675) (lf 131951865233436) (lf 99516071190675) (lf 99516071190675)) (node (lf 103916265447573) (lf 130851011411976) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804116066455) (lf 114362497499206) (lf 135804116066455) (lf 135804116066455)) (lf 3457297)) (node (node (lf 828746454143238280) (lf 9371765739143089799212) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 499755) (lf 6125057700878335901710) (lf 499755) (lf 499755)) (lf 7047258181) (lf 3375457))) (node (node (node (lf 4899086345) (lf 100065222246416) (lf 4899086345) (lf 4899086345)) (node (lf 26941055082509) (lf 112163071557696) (lf 26941055082509) (lf 26941055082509)) (node (lf 117661167575174) (lf 129754184122416) (lf 117661167575174) (lf 117661167575174)) (lf 1080995317913796782)) (node (node (lf 783713206178758790) (lf 139648178307096) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4362477613) (lf 82472499068936) (lf 4362477613) (lf 4362477613)) (node (lf 53331750363153) (lf 130853024677926) (lf 53331750363153) (lf 53331750363153)) (lf 17114783975)) (node (node (lf 7822122132367603810436) (lf 95668115193886) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 65424633159703) (lf 114358605185036) (lf 65424633159703) (lf 65424633159703)) (lf 6510321749) (lf 3473695)) (node (node (lf 1288081174635470870) (lf 131952938975276) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 4094074925) (lf 135249460641806) (lf 4094074925) (lf 4094074925)) (lf 7047274567) (lf 3277173))) (node (node (node (lf 13624254603) (lf 116557896908816) (lf 13624254603) (lf 13624254603)) (node (lf 130304812916909) (lf 131954818023496) (lf 130304812916909) (lf 130304812916909)) (node (lf 128106595147973) (lf 130855843250256) (lf 128106595147973) (lf 128106595147973)) (lf 7584194609)) (node (node (lf 79724190736521) (lf 86871887822876) (lf 79724190736521) (lf 79724190736521)) (node (lf 132504104607917) (lf 8560027915313891016712) (lf 132504104607917) (lf 132504104607917)) (node (lf 1080987069898621072) (lf 8560226095687728234544) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 135256306679992)) (node (node (lf 100615582834823) (lf 8855301933377975222302) (lf 100615582834823) (lf 100615582834823)) (node (lf 105015642742935) (lf 8560081960708442816524) (lf 105015642742935) (lf 105015642742935)) (lf 6510338079) (lf 3424565)) (node (node (lf 98967590576260) (lf 112161863598126) (lf 98967590576260) (lf 98967590576260)) (node (lf 4228309023) (lf 8707908119275567382548) (lf 4228309023) (lf 4228309023)) (lf 13282160193960349040712) (lf 6420151563962208682000)))) (node (node (node (node (lf 11074084997) (lf 86871082516496) (lf 11074084997) (lf 11074084997)) (node (lf 3825606695) (lf 112162266251316) (lf 3825606695) (lf 3825606695)) (node (lf 106115691389105) (lf 8781478923887937257494) (lf 106115691389105) (lf 106115691389105)) (lf 13429734148748914294828)) (node (node (lf 112711552868493) (lf 6715389545532692463640) (lf 112711552868493) (lf 112711552868493)) (node (lf 91277957943850287122137102) (lf 131955757547606) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 42336231399437) (lf 8560118002699601379364) (lf 42336231399437) (lf 42336231399437)) (lf 1085497268139327664)) (node (node (lf 12013723795) (lf 105563585773596) (lf 12013723795) (lf 12013723795)) (node (lf 31339638464533) (lf 7305793433487435923464) (lf 31339638464533) (lf 31339638464533)) (node (lf 990909030104334484) (lf 135252279214136) (lf 990909030104334484) (lf 990909030104334484)) (lf 3227907)) (node (node (lf 31337759285257) (lf 95669054717996) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717107974297) (lf 6124994650483552600078) (lf 101717107974297) (lf 101717107974297)) (lf 942181) (lf 3162439))) (node (node (node (lf 11208302727) (lf 95667175669776) (lf 11208302727) (lf 11208302727)) (node (lf 10920724719606016802824) (lf 112162400469046) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 1026937276964864197) (lf 101166210285606) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 69826438324271)) (node (node (lf 87420906365067) (lf 100065759117336) (lf 87420906365067) (lf 87420906365067)) (node (lf 8781505959233624260750) (lf 76974940848136) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707800064226900869260) (lf 8707655927592038826022) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16443547829)) (node (node (lf 117110136283283) (lf 116558702215196) (lf 117110136283283) (lf 117110136283283)) (node (lf 103915996881045) (lf 78074720927756) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108003719927611542) (lf 130855172161606) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3408153)) (node (node (lf 1279072875734867988) (lf 105564659515436) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 1414164371881738282) (lf 6494001589552452780046) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 16443580645) (lf 3490145))) (node (node (node (lf 84122371432581) (lf 105562780467216) (lf 84122371432581) (lf 84122371432581)) (node (lf 90671650296583557193433100) (lf 1572928) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1646665) (lf 114361557975096) (lf 1646665) (lf 1646665)) (lf 1974385)) (node (node (lf 44531361898509) (lf 131951596797976) (lf 44531361898509) (lf 44531361898509)) (node (lf 62125695672337) (lf 101164197019656) (lf 62125695672337) (lf 62125695672337)) (node (lf 132505178579145) (lf 7674674293757002055728) (lf 132505178579145) (lf 132505178579145)) (lf 16577781943)) (node (node (lf 7822230220957885309060) (lf 7084360459103108497438) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93696104703966975552176150) (lf 130851279847436) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 6241820701) (lf 3408169)) (node (node (lf 122056462221454) (lf 100067235512366) (lf 122056462221454) (lf 122056462221454)) (node (lf 12953559213) (lf 96766955749396) (lf 12953559213) (lf 12953559213)) (lf 16577798375) (lf 3277175))) (node (node (node (lf 1155085) (lf 139647641436176) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 116561655005256) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595147913) (lf 1949806) (lf 128106595147913) (lf 128106595147913)) (lf 62129454063665)) (node (node (lf 114908697059465) (lf 8855211860285916020764) (lf 114908697059465) (lf 114908697059465)) (node (lf 1080969475564880044) (lf 7674593206973476683784) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16309199059) (lf 129754184122416) (lf 16309199059) (lf 16309199059)) (lf 16376463544)) (node (node (lf 118208171532435) (lf 109961766567966) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651925142) (lf 8707691942095406694412) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15101321431) (lf 3473719)) (node (node (lf 1026919682631049348) (lf 131953073193006) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8523341855) (lf 101165136543766) (lf 8523341855) (lf 8523341855)) (lf 16175145189) (lf 83572547584016))))) (node (node (node (node (node (lf 1138821) (lf 7084252365015470014480) (lf 1138821) (lf 1138821)) (node (lf 127005875364007) (lf 117659421818926) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819292335) (lf 130851950936086) (lf 12819292335) (lf 12819292335)) (lf 7449976939)) (node (node (lf 86321394720907) (lf 7379400274593406222360) (lf 86321394720907) (lf 86321394720907)) (node (lf 8707709974640019669132) (lf 116561923440716) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1044949476249747652) (lf 135255768875116) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 132507192074449)) (node (node (lf 114910844559497) (lf 95667980976156) (lf 114910844559497) (lf 114910844559497)) (node (lf 1466419) (lf 7231916385199915925512) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 9076843016143592292400) (lf 1744981) (lf 1744981)) (lf 140204243271870)) (node (node (lf 118209782145159) (lf 117658348077086) (lf 118209782145159) (lf 118209782145159)) (node (lf 35737953558581) (lf 114358605185036) (lf 35737953558581) (lf 35737953558581)) (lf 17114587295) (lf 3440955))) (node (node (node (lf 11074183301) (lf 7084324422609508073488) (lf 11074183301) (lf 11074183301)) (node (lf 7046750217) (lf 116560312827956) (lf 7046750217) (lf 7046750217)) (node (lf 106115624304816) (lf 91270471270436) (lf 106115624304816) (lf 106115624304816)) (lf 132507057823917)) (node (node (lf 6346382602072256233604) (lf 6715398552731947221016) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131404458762415) (lf 1966192) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912724082885) (lf 108862657576996) (lf 114912724082885) (lf 114912724082885)) (lf 16577880275)) (node (node (lf 46731190509587) (lf 109961632350236) (lf 46731190509587) (lf 46731190509587)) (node (lf 93091568025198314593337380) (lf 7674737322161552801800) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 8560181070686570725444) (lf 1761367) (lf 1761367)) (lf 3514795)) (node (node (lf 84122774184073) (lf 8855247897879028072492) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288703129) (lf 96766553096206) (lf 106115288703129) (lf 106115288703129)) (lf 1990885) (lf 3539285))) (node (node (node (lf 11208417415) (lf 98965710602256) (lf 11208417415) (lf 11208417415)) (node (lf 11611234443) (lf 117659958689846) (lf 11611234443) (lf 11611234443)) (node (lf 1630279) (lf 130853024677926) (lf 1630279) (lf 1630279)) (lf 140203907735783)) (node (node (lf 96217938911371) (lf 9371810764144247308312) (lf 96217938911371) (lf 96217938911371)) (node (lf 62125695688749) (lf 6124958618387998687240) (lf 62125695688749) (lf 62125695688749)) (node (lf 53331750395977) (lf 107763280150566) (lf 53331750395977) (lf 53331750395977)) (lf 69826975031351)) (node (node (lf 117108257235077) (lf 6715389548831227346974) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002857885867424759972) (lf 82472767504396) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810643) (lf 8707908152260916215888) (lf 1810643) (lf 1810643)) (lf 3440925)) (node (node (lf 103364630315148) (lf 116559775957036) (lf 103364630315148) (lf 103364630315148)) (node (lf 1564843) (lf 8560081961807954444302) (lf 1564843) (lf 1564843)) (lf 15906676901) (lf 3178861))) (node (node (node (lf 7379382255801213173892) (lf 112159850332176) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318390292645) (lf 131954281152576) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535120453641) (lf 1605700) (lf 44535120453641) (lf 44535120453641)) (lf 62129856913489)) (node (node (lf 44531361882121) (lf 6641539521041959993372) (lf 44531361882121) (lf 44531361882121)) (node (lf 106114751783085) (lf 127552476479496) (lf 106114751783085) (lf 106114751783085)) (node (lf 132506252353737) (lf 7305793455477668479024) (lf 132506252353737) (lf 132506252353737)) (lf 140204310192311)) (node (node (lf 47832447049751) (lf 100066161770526) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015777091751) (lf 8781388846397831544844) (lf 105015777091751) (lf 105015777091751)) (lf 14832804045) (lf 3457325)) (node (node (lf 3557138469) (lf 8265006131814288850990) (lf 3557138469) (lf 3557138469)) (node (lf 864795044384964764) (lf 6789140490831622602772) (lf 864795044384964764) (lf 864795044384964764)) (lf 16040911015) (lf 3359103)))) (node (node (node (node (lf 1204363) (lf 9371648630159615164432) (lf 1204363) (lf 1204363)) (node (lf 126455515504774) (lf 100067638165556) (lf 126455515504774) (lf 126455515504774)) (node (lf 17114325167) (lf 8707601875600417259542) (lf 17114325167) (lf 17114325167)) (lf 16040943787)) (node (node (lf 112710479093899) (lf 6420178589958019465240) (lf 112710479093899) (lf 112710479093899)) (node (lf 61026184060967) (lf 116561923440716) (lf 61026184060967) (lf 61026184060967)) (node (lf 1044949476249747592) (lf 8560036937906308562980) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 132507057856689)) (node (node (lf 936845489248256140) (lf 98966515908636) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 12282405043) (lf 8560081958509419560968) (lf 12282405043) (lf 12282405043)) (node (lf 12544308438262509879316) (lf 108863999754296) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 8523751521)) (node (node (lf 7896026202252887867526) (lf 8855392005370522796062) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737953558553) (lf 135249326424076) (lf 35737953558553) (lf 35737953558553)) (lf 123709958095056) (lf 3408193))) (node (node (node (lf 2617319431) (lf 94567664025616) (lf 2617319431) (lf 2617319431)) (node (lf 3825508361) (lf 139650057355316) (lf 3825508361) (lf 3825508361)) (node (lf 46734412161093) (lf 108862657576996) (lf 46734412161093) (lf 46734412161093)) (lf 1080994218402152620)) (node (node (lf 7527046286980775231620) (lf 9371729699350954491928) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 131403384938639) (lf 131955757547606) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724033677) (lf 135250937036836) (lf 114912724033677) (lf 114912724033677)) (lf 2007157)) (node (node (lf 46731190509573) (lf 112160655638556) (lf 46731190509573) (lf 46731190509573)) (node (lf 134702322573477) (lf 8560226073697495678984) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804116164807) (lf 129755526299716) (lf 135804116164807) (lf 135804116164807)) (lf 3375377)) (node (node (lf 828746454143238280) (lf 7527091331768779194412) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 864792845495992472) (lf 127552879132686) (lf 864792845495992472) (lf 864792845495992472)) (lf 133056612319460) (lf 3539287))) (node (node (node (lf 4899020805) (lf 7084369458605781860368) (lf 4899020805) (lf 4899020805)) (node (lf 15771984011) (lf 109964048269376) (lf 15771984011) (lf 15771984011)) (node (lf 118210990497927) (lf 114361021104176) (lf 118210990497927) (lf 118210990497927)) (lf 140203773452463)) (node (node (lf 783705509597364358) (lf 116558433779736) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 35737416622097) (lf 8559928836122088685576) (lf 35737416622097) (lf 35737416622097)) (node (lf 53331750395921) (lf 8560226090190170095654) (lf 53331750395921) (lf 53331750395921)) (lf 17114783987)) (node (node (lf 117110136348821) (lf 9371720695450234617886) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424645268) (lf 91268860657676) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728715) (lf 130857453863016) (lf 1728715) (lf 1728715)) (lf 3359007)) (node (node (lf 990895282651824268) (lf 116559775957036) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 4362575925) (lf 108861181181966) (lf 4362575925) (lf 4362575925)) (lf 9003074085041038983332) (lf 3285391))) (node (node (node (lf 900803498022609028) (lf 131951059927056) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 97318390243469) (lf 112163608428616) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259970569) (lf 1622086) (lf 57729259970569) (lf 57729259970569)) (lf 7584194665)) (node (node (lf 10035389090457605750796) (lf 7526983236581629083676) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 132504104607919) (lf 6493992579054663139336) (lf 132504104607919) (lf 132504104607919)) (node (lf 1008921229187940496) (lf 108863462883376) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 16577798329)) (node (node (lf 87421443301511) (lf 7379562407478526738462) (lf 87421443301511) (lf 87421443301511)) (node (lf 135802102669463) (lf 8560036924712169029644) (lf 135802102669463) (lf 135802102669463)) (lf 1826911) (lf 3457327)) (node (node (lf 125906229502117) (lf 109962840309806) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592287) (lf 101165002326036) (lf 4362592287) (lf 4362592287)) (lf 9076870068535266164902) (lf 3506559)))) (node (node (node (node (lf 4630814725) (lf 7084261372214724771856) (lf 4630814725) (lf 4630814725)) (node (lf 3825524773) (lf 109963242962996) (lf 3825524773) (lf 3825524773)) (node (lf 4362575929) (lf 7674638250666331865110) (lf 4362575929) (lf 4362575929)) (lf 59930162339885)) (node (node (lf 112709673787525) (lf 86871619387416) (lf 112709673787525) (lf 112709673787525)) (node (lf 91277957943850287122169894) (lf 131955623329876) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15772246155) (lf 8560081973902582349860) (lf 15772246155) (lf 15772246155)) (lf 8892402629997261095088)) (node (node (lf 10134659219) (lf 100066027552796) (lf 10134659219) (lf 10134659219)) (node (lf 16308953267) (lf 101164197019656) (lf 16308953267) (lf 16308953267)) (node (lf 121510330671253) (lf 127555697705016) (lf 121510330671253) (lf 121510330671253)) (lf 211114689036352)) (node (node (lf 13745439023113) (lf 131951999451166) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825639449) (lf 81373390077966) (lf 3825639449) (lf 3825639449)) (lf 15101313232) (lf 3522881))) (node (node (node (lf 4765048839) (lf 7527055287578597376016) (lf 4765048839) (lf 4765048839)) (node (lf 7046897713) (lf 105565330604086) (lf 7046897713) (lf 7046897713)) (node (lf 125908377215173) (lf 129753378816036) (lf 125908377215173) (lf 125908377215173)) (lf 1080994217999302828)) (node (node (lf 25840603750411) (lf 98966247473176) (lf 25840603750411) (lf 25840603750411)) (node (lf 8781442908838841073806) (lf 139654083887216) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130305886822541) (lf 7231916401692590342182) (lf 130305886822541) (lf 130305886822541)) (lf 16443662549)) (node (node (lf 117108257235091) (lf 1277980) (lf 117108257235091) (lf 117108257235091)) (node (lf 101716973625493) (lf 134149546344456) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108007568553951430) (lf 8560226107782356140102) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3490065)) (node (node (lf 101165338640520) (lf 7527136367765052981292) (lf 101165338640520) (lf 101165338640520)) (node (lf 516147) (lf 6493992582353198022670) (lf 516147) (lf 516147)) (lf 7315693637) (lf 3408225))) (node (node (node (lf 4899151881) (lf 9371765723749927010320) (lf 4899151881) (lf 4899151881)) (node (lf 59926672416805) (lf 116561118134336) (lf 59926672416805) (lf 59926672416805)) (node (lf 126457260597382) (lf 130853695766576) (lf 126457260597382) (lf 126457260597382)) (lf 1144046262788374702)) (node (node (lf 1187857) (lf 8855392002071987912728) (lf 1187857) (lf 1187857)) (node (lf 3288702993) (lf 90169080578056) (lf 3288702993) (lf 3288702993)) (node (lf 62127843385361) (lf 134151559610406) (lf 62127843385361) (lf 62127843385361)) (lf 17114783959)) (node (node (lf 7822230220957885309074) (lf 8855220868584682405918) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93694038668630720082395158) (lf 1146892) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 6510321741) (lf 3490079)) (node (node (lf 1288081174635470862) (lf 139649520484396) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 4094074909) (lf 8707908115977032499214) (lf 4094074909) (lf 4094074909)) (lf 7986798663) (lf 3309941))) (node (node (node (lf 11476787339) (lf 9371900831738748370960) (lf 11476787339) (lf 11476787339)) (node (lf 130304007577741) (lf 1638472) (lf 130304007577741) (lf 130304007577741)) (node (lf 110514274869385) (lf 134154378182736) (lf 110514274869385) (lf 110514274869385)) (lf 62129722499121)) (node (node (lf 97316511015053) (lf 6420241642551826022428) (lf 97316511015053) (lf 97316511015053)) (node (lf 132503030833297) (lf 8707601867903835865096) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728595) (lf 8707800048277673082928) (lf 1728595) (lf 1728595)) (lf 16510779576)) (node (node (lf 118207768879239) (lf 105563719991326) (lf 118207768879239) (lf 118207768879239)) (node (lf 135801968320663) (lf 8707655913298387664908) (lf 135801968320663) (lf 135801968320663)) (lf 8523604055) (lf 3359031)) (node (node (lf 125356406571173) (lf 9371864819434403758126) (lf 125356406571173) (lf 125356406571173)) (node (lf 8523341879) (lf 8781713109969049321492) (lf 8523341879) (lf 8523341879)) (lf 16175145191) (lf 6641512492847125954576)))) (node (node (node (node (lf 13221568645) (lf 9371657637358869921808) (lf 13221568645) (lf 13221568645)) (node (lf 3288653833) (lf 116560312827956) (lf 3288653833) (lf 3288653833)) (node (lf 106115557171377) (lf 107762206408726) (lf 106115557171377) (lf 106115557171377)) (lf 132507057873101)) (node (node (lf 95118293049477) (lf 7084324427007554584600) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318524510375) (lf 1753174) (lf 97318524510375) (lf 97318524510375)) (node (lf 59928820162629) (lf 8707691955289546227748) (lf 59928820162629) (lf 59928820162629)) (lf 1990771)) (node (node (lf 14161207443) (lf 8855301932278463594524) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864357) (lf 7674728314962298044424) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098999269653364884) (lf 8707908139066776682552) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3293443)) (node (node (lf 10330428896601853558792) (lf 8855220876281263800364) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12416639157) (lf 6789077437138304417806) (lf 12416639157) (lf 12416639157)) (lf 942183) (lf 3211591))) (node (node (node (lf 13355786375) (lf 9371729694952907980816) (lf 13355786375) (lf 13355786375)) (node (lf 10920940896786848186376) (lf 131953610063926) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 954875284611965060) (lf 107763280150566) (lf 954875284611965060) (lf 954875284611965060)) (lf 69826438291503)) (node (node (lf 96216999387275) (lf 100065759117336) (lf 96216999387275) (lf 96216999387275)) (node (lf 1450033) (lf 8559919828922833928200) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898132620) (lf 7674674288259443916838) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16443416757)) (node (node (lf 86321931657349) (lf 117658213859356) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702859460773) (lf 78074720927756) (lf 134702859460773) (lf 134702859460773)) (node (lf 1108007568553853078) (lf 8707908146763358076998) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3424537)) (node (node (lf 1279072875734867980) (lf 109962706092076) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 1564861) (lf 6789149494732342476814) (lf 1564861) (lf 1564861)) (lf 15638241477) (lf 3514795))) (node (node (node (lf 110510650499205) (lf 9371810759746200797200) (lf 110510650499205) (lf 110510650499205)) (node (lf 90673421238059478307651620) (lf 139650862661696) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535120453701) (lf 1507384) (lf 44535120453701) (lf 44535120453701)) (lf 62129856946281)) (node (node (lf 26939175854089) (lf 9372026936926361485336) (lf 26939175854089) (lf 26939175854089)) (node (lf 4362477585) (lf 107761266884616) (lf 4362477585) (lf 4362477585)) (node (lf 114912724066449) (lf 101166881374256) (lf 114912724066449) (lf 114912724066449)) (lf 16577650871)) (node (node (lf 1237015) (lf 98966650126366) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407757334) (lf 6789140486433576091660) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 6241755165) (lf 3424553)) (node (node (lf 122058542669974) (lf 8855256906177794457646) (lf 122058542669974) (lf 122058542669974)) (node (lf 12953559197) (lf 101165002326036) (lf 12953559197) (lf 12953559197)) (lf 15638257863) (lf 3449251))) (node (node (node (lf 24740957921293) (lf 5829873772398985314328) (lf 24740957921293) (lf 24740957921293)) (node (lf 6936768500368374268044) (lf 117661166649416) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107132035269) (lf 1998964) (lf 128107132035269) (lf 128107132035269)) (lf 7583965233)) (node (node (lf 114910844559503) (lf 94568469331996) (lf 114910844559503) (lf 114910844559503)) (node (lf 1080961229026328720) (lf 91268592222216) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14295916691) (lf 130853695766576) (lf 14295916691) (lf 14295916691)) (lf 2089087)) (node (node (lf 118209782145171) (lf 112160789856286) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076626847213796245654) (lf 107761535320076) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 17114603743) (lf 3506487)) (node (node (lf 1368103) (lf 1425454) (lf 1368103) (lf 1368103)) (node (lf 12953575607) (lf 114359276273686) (lf 12953575607) (lf 12953575607)) (lf 132506789388489) (lf 6346382602065745772560))))))
set_option maxRecDepth 524288 in
private def p27365 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36d60258db49d6312bc2204eaf87920f1c1bd4ead89f614da755c16900213aa605e801086631a8c374428986620f2a141c28307860a22753c03f08b53a9600780a69d4700fc750c5e508ad360e304862c8f17101c6c1474b8e960ef43df878a9d3f00f47394e9d892a12fa1b1c36307953a6e0c7800f019d37de2c18df69d3300f40354e9780ca001c0674dc986ee37223cfc7190f3d0db61b68db78bd6083231bc56b0c6d1e8e3f287a28e8b1d1420d4517809636da289c5170a2538ce02383771c653a56022845a9ce717ac7394e87835a3a1a297c5330a5d3a4e024853508b139e62b3851e8fc700fc22b47c98fc61f22359c5b90a121aca2dbc2590b6e129473c4e918afe16523c1c7e90f060ef2747c405084d3a362d686549d17177c23e84569d131b7c1bf452580360192290c5210a8e1492743c01b00d53a1636f853c9d0715a40e44e818b4a195273fc54f0a9a14da73ec3c9056539ee1e182b286570cd419583ca9cf3181c30c44b5896a12ac2a8452f8a5e154273bc179036d39d636785ae8f3711d430247218e421e6a739c36d042139c630486549bc306a46f046818d02176c32a46cd8e6e1d42365c24d0795070e0e1815a8b3f1b342cf86ca9cdf17846f74e6d88221f162c381de84d309cc13483ca8f3b153425c453f8f3a1f1229ec53d0a9614fa6e5c04b1b9539ae27d853a870300ec035437f86fe0f141c047db8e12196a396c7db0e5939a600480050311399e002818a9ccb011422b434f8dae1b640c6434b869e0f041a54e638ac239862be85909b57012c6d54e5f82e6161429d4e5d828615a428f4e5b942a39661e783d11351395e00c8065001602aa0c8cc5f033a2f8a0c6c191001a06326f5c6d91bd5395672a8e57186a08bc6304e57846608ec6154e5595ce2b741188ad69ca7008c0fa4e5197c6317c0cc8c009c9f045c0a94e4d89ce165a725c5610b2118de007808f1af918ce31b85a50c651d9e3e887669c93072408b8d7c9c8f090c14d4e458b9a07f2289c5130aa1390e03980a69c830efc71fc58103c138f620383789c77045c0c54e399a8a350432f8d429c6f045c0ac4e3580e6033a67cc07301551aa6354831899ef33dc67c865f19e936266c485509c6717ac1094e078802381a2ccc5610ac611122cbc5990a8a165a3f5c7eb0ef71f7c3bd4e3185020a2412380a89c5f16042c84e2d80e602a227ec4fd0d5938ae03980cc9c53091c0084e27880210823eac5d90891112e01b844a8eb31d643e787d49c4b0c3c1e54e238bce16ba710c03d041d387e0068e1d801e033270dc24505651e963ef87a48fc3007c221479d8fc21e7270cce191c36311410a8c349c3708b41108c269c3330a4629821b18752d5601d8066967b2cf407480db17552cf659e80e316a9385e08b81549c2b077c208840d01a502c62c384110e1502b605680070161384e26780ee8cb3102432c4e118ace10cc25d46e78b061b9c3844e0f87ea05840ea4e0d8c06137434e4e0b880a1b3c3844e098afe3812703c24505ce0ae2702c4050e15380e2bc816303a62ad629687230ea529965328ab30e222ad20aec2ef0d29055e0ab800902b910ae00e84298b960ce40fd406f88560efc214406d80de00140364e01805210fa38dc5e908ad1c66001871b0e3137fe30684989bf301246fc4dfd8d9e1c242a586ac9b330b9c6cc4dfb8f721cfe3ef873e9bf314d46dc4df7881e1c326fac5bf087937ce2e086049be317b41074def86d608426f6c3a50df537ae20587069bd31a2c06945158a2214542a84de78bc2083a6f2c567097d378e187837a9bc3045c0c747d789f61542259c5c5096610f23e6c7e10f991c8639087d69bbf173401584409bbb1a441814ddb88f237662ef84569baf04641e54dd585420a7c1e54dd380f203326e8c5e50bda0ad26e0c70f13a90cbe19785cb0d4a1b0a3a7cdc10e9d373e30486509b9b084c2f385eb0e19372e2f684569b9317ac1084dc7822e06226e2c4db0b21358e2b28d629b870f946ad4dc18fd21ed26dfc14d027600420a3c137028e00426dec2450571356e2b48d5a9b77159c28e4db98bd2116a6dbc5ed08b536d62f682129b670f7c2134db18ac6136c25d4daf89f6148a3e5c7db0f9536b62b184ba8fe31f6c3f84dab8bda08423d4c7e90f511eae39b87b68ec71f943b147238e461eaa6d4c56b1b4f0f7c0e64d658ad635926d2c7750fbe1d1a6d1c6090c5d368612282b49b3f079c6154d9d8b5616b43284d9b8b4616943284d9987ba10821d9c3b306b5365e1c18d9587920af26c9c0a10399364612282849b1f0f0c15e4d8d807201a400380cc9b1701040664d7987d635e2392c7250e6a03ba3a2c78f0e6f1f943a247278e4e1cda6c4c11f03bd1dce3f287729b0f13e42964d858bca012422b4d83861e360612283e1079535fe1f18141039535f60e681c907c605626bdc201187535e6184835a8f2f05240dc465982e2077a32bc5c90885034e32b85a90cb10346068800b01a51ca639487969aef05d40db476f8fa21dba3b5c7e90ed535d608b80109ae713ec28f4d71807203326b7c78d1adb1fa43a74d6b8fde1d5e3df87568fcf1fa43f34d6987820dea6b3c3db084135960528d6387ca07326b0c07f037e357e0778d5d8e8a1f943984d5b8286072a6acc55907a606f26abc57507de07526aac4930971) (ReplayFast.packedGroup 6 0x407e204818103b51ce639c87c0a03b0b5c02a80f284cb02840e7426184ca0ed41304d3787b201fc0df4d2b9a562cbc2318d36a03713e4287501982820d2a80bcaf71962089c648462f8b8618bc80ac5ad0d8507f62e581fca027103c15dc6d70b061c2215bc2bb078e0ada741c1431d053f9e1f18fe6a0231724379500f8c964022806c177036d402e2bf9009881e1c2a803c5651afd401604d81c8a00710147f85001880a10827ffc40105fd3ff62b184f09ff710047fcc3ad1fa13fde2b289269feb0afc7ce4ff38a8e14ea3b0c57b07fa1b1c3b04ff187b60e9c2124fef8086082a7f6c2c70486185404282629fd7138c2cb4fe9880a10927f3c141038d3f962e381f88d4f1a9c2824fe387b610926b5c7eb0e051d860b387031ad6076212fc7830ec2097a7f0c4011fbf0ea42124fdd8b8e07da7edc6d90e111dc63ab87709fb3080414a4fd787be3e327eac2f900dd3f4e2b0855a9fa30f7c2124fcf813636a27e6c40105de109a71ec243058e098a38fc64b1bd51b961028e3c8b431c7c2d046e18dc21b947e5c6270c4216ba2cac2f51d1d025627185948113025404480109f930c3c1a44fc78a9a12fa7e2c4bb1f8717142214fc18292147a7dec5651f793efe2bf85929f7b358c0e58021011a04cc0084fbb8ef61d4a7dcc5c908813ede2f3820c9f630f947d84fb589fe04823d3c21919751d363a687a69f6713b42cb4fb18aca3d8a7d7c3ad08493eb62e381fa9eef0f741738f769f5713ec29c435984020d627d4c2f51f393e9e2cb8fa589da2a9a7d1cebf097d3e860a483489f3f010c0084f9d875a01ba7cdc4f10b2d3e663b7877c9f2f0cdc01381fa9f2b18a404e82849b8f01246e34ed98bc63b627c9c3ff074610827c8c5810cb11e1618482010f0a3e3e3b782969f1b0ffc1d184249ee310347b84f8b8bd2114a7c4c12903793e1e1a68f8587920a027c1c4fb0a353e0621083c705013dfe2bf8f6e9efb053c0e54f7b875201ba7bcc2ed1eef10042134f758aca3b327b9c3090f05156e2be859283830f542ad8085026207027b8c0c51c7d3dbe2b085929edb031415c4f6b9b363cf27b4c5e104193d9e2f487e29ecb12642a84f63813207327b0c7370e793d7e28f851b005235e26b3c3ff0736359a5bec02703e92d961d1806e95832b045b2822f16f93d762e081f69eb715946d34f5983ee07d42d18005041d3d5e2b281cc9eab012422a4f5387fe0e842124e13810602d416281d71c263d4639a87549e9f069c71d4f4d8b823ade00e81f888fb11f475b4d75808235d208cc11906313bc60218ef09e970a6c3b787849e9315fc3844f47808a3a827a2c33702ad10c628484308f87010c3e14e8d8b563a327a1c6870c093d0601181f89e7f172c0fb4f3d8bb618123cdc5bf0f353cce2e68f329e5b009c7964f3b8b0a07820e1c02103853c1e2e6802b1e0d3ce601385cb068607ea79bc025087d3cd62e6802b0889094630782509e470a8c7914f338056110a798c4731d613cbe2df847f1d61195e01486569d6300947584f2d8b820cdc0fd4f2b8092376278fc5df1e3d3ca624986109e4f177c3024f25861e0df2791c0ff05fd3c86082869106093c7e23c8e64866709b419981f49e3b172c0fd4f1b861e101c1be4f198a8a14ea78bc3e11b213c560b681209e2700ec0d5806a9e13007401e8f089e2317040fc45918a961642787c03b00c93c360d380649e1700ec0344f098bc21704783c211041e07ec3c581f89e0b17340fd4f03878e0a12780c4850d22181277fc01f090201a277ec5cd03f13bee13781f89df300ec0d580649def00740fa4e8b807e3a2a77ac01f090601a2779c1410ef30f8c2b581ca89871de41ad44bd897a15242614ef1855e179c1094eef822e3aa471d47c3855e1f0a657ccaf18193bb618783449dd717ac1074ee9862e13f2773c24d0b5d3b9635f86bd0889146628c84449dc716a43164ee18806109a76fc6bf0a353b762a5851c9db700fc0324ed99b3a1ba276bc3c303990d961b2818e9dab179422d4a398ac214724bcc4110b73161c0f044318b7210c24b2c96512f2058451c496582ca058c4b24003800602ea769c01f1da316fc2204ecf861e0d1a766c3df03953b2e20181da995f14a46574ec986220482763c03d00d13b162f3821100221f4618a81208e5b1f4464e8c8b0442324a001c72d00053b0e2b38ec18a3a153c25d4ebf8a9a164275ec03d0f9d3aee2c081dc8caf146432b4eb9807e115275bc03f0f7937fe2c381e29b2f125403d44ab880e365a03ac075095637fa659c67d0cda32ca6c9c6fd0d461bea6bcc5c50881358604380108fd315941f181cc8fcb15940e447df8afe16562b185948fbb152c28f47d18fa2325c10e8c8e8fa3089411b8c888f9f0a943e1c5e7041d1efe2f684588f7b177c22c47b387b235822dbc6630b6d1ec62b58d928f330e1c6bc47818f321e023a6c7990e991ce63cc87388f131efc3de47418f7e1d0238fc7b30e3d1cd63e887348eeb1f7c3ba475f8fbe1d7a2a1c7e50a851c763f2871c8eef1fa43bb47878f9e1f722d0c7c30b41150e3d88542877b1e1c1de47858f120ef238ec7850779000e38e80028e3f1c7c0014eb58bca114a3eac5651c5d00de01b87d49b3310046cc4def808e37ba759c5e11be537260238dc89d2717a47494e6f808e39ba373c40b0dcd)) (q (ReplayFast.packedGroup 6 0x45f400d81c6a303152c0ef517f8526315a8bec01900c9010e2f58042a2f700e40328007019538d601c8e349e1f39a47874ad995b208bc1118c2695b32b6410b8ad6a2f345e4112822315cd45e6622823b15b10cb619683caa2ef1ddc3a14e9780723a5a8bac231184d45ce18786d906f545c600c827ea2df3edc6db8706a2db00240c7516b85720acc2f39169807a08425b9cb73161a03645e2516799fe33ec32f8cfca2cb002c054516380360d2a8b0c7770e754536207914ca2bf1b6484050af8c4e42ba8aec16106b5456e2bd8e0ea2b336dc6da820b008e14f230ec7c306f5186e1e4834c8b3718742cd861aa2af187c79451558d7e454e0a4834aa2a3178c374514f8d8a18e4381514d8c9e193487d514b8c520a0a6ffc0b10c8637fa887c4110b0e443a8a4c3c7050d451e1e99076a28b151c29c5143807201040d844b189621a528a0c5470a9e130289fc40f0b0e02c415481e0a27b057c1be4fc78a8a3f1a889c2eb2225010e021820ea277154c6bf513984920f2a89bc3e103de1af41a34eab82de3aaa89ac03900d143de05290f68b73104405985b8a2671af41a547258e4a1d52898c1691f6944863bb876b04020e348904f0b83723c2c0d9512f87f2075a896c3111b0144ae14a83bb06c144a630090fc818f0324063426582960992868c0b507f24342893cba91fde30f2892c2011879448e3b38748978f02cc5e3512186b20eec14a46a183da38b200ac6a10029447e0f0807321c544761f0862703de0a1a32cc5870cb1446e03b90e2a23304e40a58010a22f159c86d5115886612f2889cf070daa192c6f5840f048a43d2888c18303bd443e6e680430b7144362d18e80a217179c884c047041d3a6e84086d91d35441e06682bca20b0f241e18346818f031c0084d8983be36240c746b386261ab200ac6b30029440e1a383490f2b009c0fc47418e821e52880c3130d7237f26fbc6d71bed43fe1888010a17f18ac0f786010d7a42fa87ec6bd0de943ee6c083130b5d43e61008bbca1ef15ac0e750f5856a43bc15c4baf974a2e8c10d8baea1db072c87681cca1e7008c78850f1808639ca877c043042143b601080aaa1d707340e5802119f12cf6301869281bb2cf45a88c4f01ba2e9a874c6030d35439e18983caa17342e41a650e5879609242d750e383be078402080ce9adf35bc20d4e9b8b0e104484081df03c21b5c0208e9aa1c3003c0c750df95b6437461d4ea789223a9c24350dd807a082a86dc4330971436684090670161435e2c384110e19435632785aea1a7092479450d18af2075a867c78f0e6e41da866c3e5014a0a12865c64d1e51432620483caa18f09243084efb80463bea7bec3e31ef943160b3857903a9430e2a784b8a183052429050bf886a173a85ec4330a4142ee2d790b5040e0dea85cc3c9050d42de1968286a16b1b4c36e85aea167131402680f2a1630f8c0e550af87c20bac0f78245050142b6041902aa157191432485ae9c270fe47094637800e18da827c6bf209d42462b49090a153100c84150a78ae2361a81ec57920793e261eb8f889f2b0bdc7ca4365823a0d923cdc3d9207110c62ef879a802b00542184f4f80763d3a7b1c3e51ec53df62b48f7ca14b100c71f50a387be356a28cc5c90a313bf60158efc9da7120c76947bf80961efa722c02b1c8942862019020a073157c81c509f8abe1d1481c509d8b02164a0a6c14d039d413e187814f209d426e36986dd206d42662bf840b0e11425e2b1909589c2163a849c3d105b6106a83bc55f20ed42460a786bf0a3d3ef61f28fbca11f02647f3508d82c2355a845c6d906f9422632580b0956b2ad40ea40f183ae3d44078508787c6356a842c57902c607521d9c3b308351ece16e87b2a1070bcc21350818b0e1044384507f8a8a152c7e0c6bf1f8141f60b8840906f13e7e15a82b900e63e7a7c2c3e11f0a0d1a83dc6d70ded41e62b581cca0ef02040df4f07881e192c3834e758daa39d26ffc4110b0e02c438486471ce92f1e2088dfe86bf170c711435d86be0edc1ae427b8b8e09ec0fc4519805214625e1c03b022e069c0c74acf807a17ac7834ac995922b3c11c822717792b3e5e3821f17852b265638ac904422b3a83acac7042a2b125dbcbb7177a08645645073800a115a838c6d71f1541be0208192a083177c3fbc5bb20811fce3f987f70256200a3f9c131025a1fca836c39f0756063213ec02304f91c860158fe48d671c84359506b8d1e178482b427d8b8e09f40fc50698dda14ea833c5e30ca93f961388fe4a07f40fc77c50658d22041c27850638206418600c8068a0bf15ec0eb505d800a03526f8c04b1be1416e4048829010a219a82cc0b51315415e2dd8604a08f171400f8481208d41561d281790dbe0df2829c6df0a6d414600d81b28d031824340504f873e0d221a1c027068541360428820a09700a47274e238c12388a824c1ed04fd411e2568440a08b16a431a50438bc21812820c68d0c0940ee2e5903aa07f0dac734503d82c6074a81dc33903ed40e604281bea06f187c31285aea06b17142e1851aa067161436f81850a7540c63bd8790a05f18342a8502d8ab23e220c1c17d030600422a1c5730ab2150a1a1c34303f940ae16b805101e540a62048585030a077a813c5591a6d4096204817103b5408e2c2817303b940862c2817303bd) (ReplayFast.packedGroup 6 0xb7c93f481390260b7c4a9481390260b2440b49538596254a83cc09b20f125264a482d7102d0d661f98358951f155c2aa8a8ea31301548c4527f85920b5441050e18016438293ec2cb0582209a93dd20d0d9a4312900c00d000a056a0ecc57902ce0762651c6b724013286650870119452f1e0428615178d420e202908298230804608527987f2421293bcc2b1eba3182841c3dd210549c61609270a4eb37840f1527385e636ca7d6c285004e3eb2938c243052d2f960f382d917c949be77e8fdd1ca612f2936c3a100dd0c961848129064a49b410c819e9b4b04c4903920c864b0c241eb812922b63694192526d87fa0584936426984d2492a936d1e122b540562e190150c5949ae184871ca4d3394c5be81c6a4cf16ec2e186f49807300c3378c04a2bb0fd48ae52658ad20732837c041031537866f083ca8197032c83751b7819646da930c00f24c1498e04f813f038d4986208915f0576063a7a5c60f050d37861b98f4a84d342041ef91970822161c0ef836f230e25e40588f4b079601dc13481c70576378270ec0411c3a064a128c03904a203328e3c007238d497e00380050199497600e80648197003c00680ca9d03176c740525b8c0216ba92bc0c720cd3eee1fa838906123eea7a5c11d0d510d4e1a98f4aa3b70c24893c3f51f751fae1fb86c723b61fac1ac51258ad604fc92b51118d7e3e8287bc585222140ae1f290f69fff02d41c49126847f079c1718051072e08fa0a6c56907ca027c0a647698102357483b476584362cba3afc3f723b51cce1c491248e4f3ffc212419f87ee15ec0b0819f03a908fe39982610eca1da43af8727047e19e481547338cde19cc11f8733205549660f38c2896a72d4c7298c2a86530c24194525781420722927c6d1249d495636885010a6d494e35786f2a4a31b4436d8fcaa49f1b6c81b5233839e1dcc919515d8ea61dec8ae524d8ea21c7612183d50e39492e1ef8ee0a19b18a4866515d86120e2c8ae52498dbe1bda923c3871add48fe2b384c1247e12fa922c66518a50ca61eb83292419490e007800d019d490636b8e6aa05f40bc833523f886613d291ec3dd1f190d6e1c5835aa4770fcc7b9523987ae04a49038f88a46f18e414c52358042054a355c6ab0a060c62919c123064948c618b837aa45f0c241934d6b880e36821b0c3f71ad60d82198c6fb06621bf2916c51d0a3e1aec220522b8a4215b2914c00f001202a2913c00f0151476e2bb91daa44b001422251c18dbe1bea8d8cde70df540961dd830720490ca60988328a0fb058c0d0503987820df2752c31d189138f620491b08387008475281c2978f38f48919038855b47043a34077855a01da14dc3b702be2f1c14d502586f607fc14b4043a04a05c4021907ca447171c14e52218502008c90fc5c103f5487618b84fd8d6e13f2399c75f0e650a7600e81fa85330a741dc8298a4371b7c0bc8e891be214f290cc5c10505445626e9114a42f1abc37b51b583ce46d290ac4f51861484e35d86b721a94846818841aa41f1aec37e520d87ae157409881bca18b0fd4862470d9b6e3edc386520b82d20c62904c02b1e09481e3a3877506493eee0b3857906b63eec0ea520585de389a6d2c7750ea50ca66d28328a40700240068064a4031aec2d751ff850a0a040118f1ca343468463046b58d9a1e6a070c0e115b51ac63308b5c8b3b1ad42ce86b0a1ab193486a516da3f245b405551fd800a05525e8cbd1170e036459651df9c2e477a8fdc349004e0d1a8fcc00b000a02aa8fbc57b07fa075282fc3fd20bd47d64bc840d23ea109a8f8c40d23e147d615480b0a3e713d462e47cd87c61f328f8d183019200ec0ed51efa3be00741a247cd82823d047f346418f9a19028f6c24b011e365a8f5c3eb083547a62e085bd069518d62e18634a3cf1cfc3a951e589f61b962198dba8303060437251e3829607cc1a551a38bee468a8f0cfbb06ad477e1a291bf03f1477601c8e2aa3b71b1c38151d9861e1af435c90baa3af13ec2b384330a3547560c0817b0021474e8e68047056547462b38d72a39f0084011834aa39b0ae415991cb8bce08423ebc5670fad4726208911ea38f00140674251800e019203bc07704a109962b583e304c947162818550a3871d4c8e0c73f0341053e35f8569029d3d068df8f4106893f6e2058fdaa37f0d142e58348a1930c3c864414f829e35ca8dec6390d3546ee1a385c72205067e3a9873f033d453e8a786f481db3d4407651b9a246098a8dbc041031146d603f824304b946ce30186fc8973159c25c51b18b0a06140f151afa24609728d6c2311975010e021837ca3572bec5768231160146368c68eeb06f945e63238706a2af190c8ab4c3da2f22b7461e822718c146a639a80f2a34717ac37a519b89f22ad62bc8ab49abb35740794f619ec206928b2c55d2345325e8be801922c91e9e8cd8c970f4e2c3a8cdd19b044e08cc64451a787ea03c28d2c55d07a6468e09581bca343086c61e519f807200f4159519d82ea1b924f3c2df0596279a8cdcaef04362be28ccc4451e6a009413f519788061092893c201224d465604081baa32708d411c821f198546462fb86fa8d67140436886b90d65463e6f790ef03b52c9e2308b26a31b0c3c1bc518b80a22b4a8c4c2cb04022be28c3c1df008207828c2c3e10296027c0e3518380ca))) (q (q (ReplayFast.packedGroup 6 0x32b466bcffd0ca10c7e0e185dd0dd61bbc2d286010b8217f42dd85bf0972085c32992ed1096329418f8cd6994b372482881b68ca708bc114806d0ffa194c1c886d910a9070e2f885dd0dd61bbc2d385a50c0217042fe85bb0b7e29bc25c82e300aa135c65291f3038601b43298af3255e382436c821715fe0a946db41c385c6165c7fe81c30ca547ce58b8d1100da070e97381c309e1418610b8afc9ffb165c6a2cffd1f7d32962f885dd0dd61bbc2d385a50c0217042fe85bb0b7e29bc26b84b920c20b8c65284f5199b30c46a18cf3042e19846668ebd1a89329627a8ca4a0c317f42ee86eb0dde169430085c10b7616fc25c91f28ca72bcc59992af042e198457f8b35054a194a7ffc06d15c929be25c886305c63ffc7c092f5137e286c0f38c99192618541cb838914de232c51d81c30db22a043878a849fff12e443192ed14363ffc03688cb00a20e5c56e4fffa5da286c4319061137e0f7417391971f1a27c44be8fff147541869768a1b10c6094c0f382ff08023fe4493807f24ee41845a65277a5da286c0f38253036e372456c9276897312e496b52ef83ce0e5c64952d795064bbc4df82d925fa4b942cb8a8125ae33cc3398cfca5af4b9497789bf020212f49768a6f1436133496b52fd95064bbc4df82d925fa4aba25cc4b925de01bc97ed2ed05da19546568a2303ce272a656ccab0cc232b2652cc31165a08bc68844b9a5de3e9c4ea8ab325fe2aac25c8a93098e329497292fd18624bac0f38a2c994b3e9c55992ff155612e454984c725de275465288dd00ae2ccc5908b1715e62cb42528229157a041458652ffa5de275497f8ca511ba015c982cb17072e4c0e9768a2c994b4bb40db8a2d1d26079c6538af308c6329297fd2ef13aa4bfc9758a2d2603079c61952ffa5ca23740378101097a4bb45498a2d085e0e5c68644b9897201ba97ec521003601ac006806f02024bb40a992fb87be499297cc54f0a92146a97bd19700de0f7417f52e780da4b9c7cd4fab8afa3eaa830cb7320c14bd61ed92bb084532466488af71636085c5814c91a5ea08bc1118c90a5eb327c10c8cc4a5e308d41178c9897cb04c45f252e787ba158c7d792f125cd12e62b3851b0a9e12e408284c0a5e7159c28d52ef85e63e02972c10700dd41468288ec6a3fb00348fe41c3a5ca138c2b18f9d05fe4b8c975855b0b261004977854d1ff213045b981c320c606e27c0c3dd1f014b9e1ff92e6a5e30f742028e0908460b9c32a52ef9f7e3e3437452ed87b64aec21252eba5763fc27c1c5611f054b8e2b092e28eb31d642ce52e98f561632973c55b0dd14b962b1879d0b1d4b8e28d854b0b2543de20190f6a5c315846b952df875a46ca96ecf890d9a42127d0c30f073a3e8296dc1df02d2031a96cc40f0e0d4b5e0f38c30a5ab177c22952d38ab22022968c3d7037945ce1cf9172a32b157c8ca52c987a64b220ecc3f503b14b3e1ef9196a26304dc89850cb849a432a827c3e3209d4b362b0909ca1530f74854502d87ae40b23c2c3f30f093bbe0208eeea13f0f6484f527f87c6446487f834ca32732348c9517f964211ac5984bc1a2fe2f045e9828f178945fe93f917f19714b2e1ec81bea5930f644de515587564552057c00b000a02ba4d6c79b13590c4609a8310932b15cc2ba857113294b1e2e48444a58b15cc2ba881ea5870fbc842529f808e38ea897c0b5225d1166024845896e7002c00280a69587009422040db96e6036c56680e5167d03ae6e4853681c3038494f8ac301d62eaa667c2330432333a127c24f0c21345e68b8cfb161a08ec66f52bf8d7a4afa960d0b9087d4afe0f785ce99a33344598822115fd4af61ec81bca5770f141df8346a57305040dc52b7801e002405552b582360552350c3e105021a841424e2787b6389a959cadb18a6089c61d4cbb88de34a258ccb1919754ac61e981bea53711a42378d249293252416f929aa55f337c586822f19294ab679984bc90cb21ac2638864a557473c67c43118a060c42954cddf087a38042e4834a9a2f345c11a82371661345e58b82391a2d4a9e2de85c1068d334610f823919a14a962df8442a547155453050b9805642e28c9cc95197208645864b19a3262c64110823715f52c668c98b01043a2c62950c3e321fe44641a44c8d991a2bfc10a8af2991b08ac10f8c8c9e2b02044714097812e004209ec13d0a450c461888f14a08b168c8225283866e4a0a94fc0e101be038c571529d8ab2155c497529b90220b544a451a1a34230aa94cd0d708223a4c0ef529786960d241f081f8a52b0f8487252938ab2155449e529198f2310c1128c5ea51f34d46a0846916593e1e1f08f86a51b171421e40db81be036c55c528b87a60f4447f5289807e313e00e8068974f1d3c0ea40e1974e038462748ef810601fc47751ab803a44d264ecc9d25164a2410d823323554a2e64e823b044a46aa944caf1044e322a64ecc9d2512085c11791aaa513330c10c8b18993b3274647822315e932a66549289043608cc57f528995e6089c6464ca999522cc410c8cd0a1730f84012802921714a1e1e483c3069932ee9438cb5197608ec57c5287a50e2c3c1128b04a50f089c1118ce0a50b0c4409a81209337155c4c1495392a6266a941cddf06721482940c3e324fb43fc1e5499ba4fa266c16b8834a4ff0a441468cd492a7) (ReplayFast.packedGroup 6 0x4cee1738e8e978f0f645e3533987be3de270dc2e71c3510861ef8420a66f06745ed5335818a25e2991c55926454cce1e98b78a663150455a532f875a01bc89f92f6a65b059c8cd532b880a3fe258fc469163d3d868b2812b1ec14ca63a792c2a61f103c987532785e20442786c41105753b3e7868ecea64b04b453e53238b1a1eac816474f8e9e1632990c40b07461b6481c8f92a63f102c2c381df21020dbc037531d87f24b7298cc3db080a0be498c531b8722079c1849238a6330ea421152cb80fa4b2a860c6bf21811d361f6841a85ab079c16a8c928a1f48343a6850ea62f0be47bd5315885e3192989c6cd24194c4616687a6a61f192c15c530787b64c1a986c411204140162b59004a1170c3c205908aa617118c57353098822438a983c30f07360d22982c30f07360ffc1bc4fdf88063f7a7f1c3a91fc54c0e301869ca5ff0f6c1d48fe8a2e7102c8b952b980c64ae297ec52918354bae2be8536a5cf1b0c37e436786ce33ba96bc57d0a713cee2018f3a9c37100470d52bb85f23e72957c58124ef15942c952578a8a072a90ac529168d16561ee8594a3e733a42318ceea353319c637846315c943ce20681e0964f11bc593507185d63c5a656c3db195941462748596a03310340ef4ffd88220be47fbc3db084d34062f186851ce10d9e680852918310d8e1b383629f83040c8be460b8c12182c15c4f8596622bcc1168b0c9f0330cc628822b15c93d0e1ef8fcc81bf314457280df17593c8663c8c51046e317a786c22d1e193186116822918c13c36767823119b93b3e689822919e939e623b8eb8885710ac7cb8e789a8b17942d74d1980763c32686d20302b133e607e91aa989f1c0455b4b85820e01b253cca790c7629d232fc5db1e851866303865f0c312dae07b8cf896b31b6c29b4b4f9e66136c79a4b4189c213b434380ad16b22d0427684e1015a2ae45c284ed09c202b45b584ed09c202b41108b4e970b139c27684e1015a2dac5ba822d16992dd601e8c4e96d71a2c5a84b4189da138405686870d162d045c28b75044e2daa5c2c23909c213b434380ad16b12e062e492e09683139c27084ed0d161a1c0568dcb0f8634345a08b75170a037c1158b631bbe2e0423188629a1b08e45a84cd7a1c2438a666c1551fe2056a656c3a92409329643d861510d12fbe1ef81c696f304ac1569164966f0f7417a8426962f139456cc6290d312ace20287089503160420181de94fb0584707838b238529be1f08d8122721952299c5331f1521e604d84bc8ca7124c25f45d9a1561a622d8c4bf0a9e3f02225c03900cd105e36885ae863f09bc77e41eb84de43ca0e1c5d90895005e00b81c314b9005e18f86ef05c229f400b81eb19be0e344d986d90e22275a0f5c017063e0b843778cdf0b76005c37585c10dde3e1418f8393071a283c36c871103d5005e18f80170e2a165c55240178dd61bbc30085c10b7616fc18f887914fa272c00b8417020e180418f85fd0dde1c4438a8aa518be35140f54417898a0b8438885b115020e4c1c68399082e07ac36c88bf141e0d2c88283e12032048c143891900fa04142ae81bd10aa1d2402a91a88b631c448388e9303d62c5c02b81b711c107ae1c9838d145e194c52640178dd61bbc30085c10b7e0c7c43c8a7d139616c40f58711002e29bc1749071155a2acc43e8055162d2ace1c9839911c245545174a6f9be21d6656c8a6f1855005e3888a8107260e6400b8ad91b9236dc0db86d911c1005e1748ab300aa2c8459b8af30eb2005a559c84b10ea45543fe4a819a1e34342318b1683d71bac30085fd0b7e0c7c38a8107154a4b8c3888d451559005e00b81ea94fb170461986ef0bfa16ec0e1831f05c229f411785c104a631441828ae5020e33343398c7a94fb094c68c8cdf04b619cc5bc8f211a2121e60e1860114a2180418f88790e2228ec36c8a8490f31bac37786010b8217f418f88790e2a29f43888a8494fb2a041c986d71f7e2a042b08ff714fa04c45f78a81193629fc2bf83511566057c0b3897d0822077a43cc5a50e221c5454286d91476286c1c686d70db20d2c95d8a8114fe15fc3858ca5119604d40a28c9b1566059c43c897c994b059464d8ab3983637245e18a6f9982086458b4879a4ae25e2329c30f226d15de2b1855a8973158c2c9431f8bfa2a9a0e1c5bf0b7617f42e086010b4a1bbc37585dd0972070c43d8a8300aa0c7c036930511b90c7e2fe86eb0b7618040e18a830bba1bbc2d285c10b7e12e443d831f0ca61b7c1ff86d9155e3fe455b8577128221e4555852122aa4b8c0918a2d154a0f5c26a855925d206f243cc1c30dd616ec2fe85dd0dde18042e085bf0b4a12e418f865307fe3fe44a086d9156e1b7c5578577150621ec36284f910f22acc7d78f91194a0f044cb837907fa057c55a48798aba13542c687b70e6e409c90689d5145a0f74767465394920e24981431f8bfa1bac2dd86010386177437785a50b8216fc25c8c9b25d628b40f389d507ba3e041738ca51f1a282466082011491070e2ee86eb0dde169430085c10bfa16ec2df84b90386346433086731a36344466b84f48387070c2f885dd0dd61bbc2d385a50c0217042fe85bb0b7e29bc25c831f10f2134c90a8653195a1c3c43e4cad8db221541c492eb10950c7e2ee86eb0dde169430085c10bfa16ec2df84b9063e)) (q (ReplayFast.packedGroup 6 0x30475451438286356c8928e830782023c8988eab00220efc8a181daa7e3103406381daa7df0b6c9d4501f8182407a9f1d3e312f14fb62a68ed6a7c703049f151d5a3aa2f0a9f5c61904d14fa617c8db29ffb10442c38ffd223e2fba1aec20106b94f9e0af9038a7cb124c2d7529992f23d1c94c53e3817a36fc80253e1828e004421d851ca7bf158c84e53dd88a611542d1800508814f6e2208f829cbf397c29c86db1cc94f661e983950e8a3e2284ac563212937162b18dc4a7af018c0d853d5892a051a9e9c051072e06929e8c3db1c494f3e4fe80b513114f361f9820105960a528bbcf8922ee0d6a9e5c60309ba12423dec0450f793b5e5c38ed700f54f26010922702a94996256928c9e27063c7894d958bba320250cc24b00f5248e008815302b20234932490d804e487a464c245057922c61e28d94910f22c4486888702622322486c129025a248a458c90d116204ac50c43238bba005c7804015864600529e3c02b085141d62ae854f0dc92ed683a821f04562ed29e2c21d04522bb293ec68d0501405e2b28e608437405c10d8cd904322cea10dc23304362c0a209c41324f94f0e1f19078a7530f3c9d453c183ce46ba9dfc57d212d495e0b38b9aa12b160484a47d39dfa009c29046098e2621f2075cdab01d50dd67db8db70e090dc634d86090d3900ce1ba83710795000e019807100051f2e92b81de8b3b17347cb459b8b3a166c3e587d288ef007c01f847700d14ef6369831706f9483e00b920ea77713842cb535983ba076c2a29358831f0024002818ea7730f747bc53b78e2623129dad20909793b160b58ec49d9f3b3c61851d98c8e37aa890cdeb074a1b64321864721b7328c37b487989ca21e27efc39f23b12c9e1f991208abb159c86d41bb8aba06ea30cc3db1fbd16ce2d9861888d711ac5934b1785ee2c5a709c5751c254eae17b93aaa7270e949c94d19803634629b7c58526dd4a8600492a0a6870ffc9a1508b873e422a14ec5c10539434e31190d29d4711ec7514d89a30e3622812c3b7204944ae1f9912aa177101c85d516da1c245b28ecc40723b144861649120a5834a3496052998b0e4a62888c3ab22214ece18b86ac9aeb101415d47c58f8a35d44bc53b189fe14729d7c24521994eb61628724a75702748a551ad881e0f2a645c3e523592bee645821504562bea9d4c3ef248e431298ac4c926294e9e1cf8346a74b0e1c84f539181021c9290dc3d720ed1c969ce80b50e49157e1d2921a837b0f4c2af81bc9fe73fcc2c742578afe403a12ac25516b64e445a6825716a14e8e2ba8e0ea7430b0c20d539f8586427a9cec575225d4e6e3a581c0a1b7137486d4cb584422bd2582cc8b160a086465a450f89f2143a7d1c5631f4541a608385969ae7158427d90691ae54e663639126a72f1b1c1ad53958af2058c9b34325872e0c92657cc6f190214a46004ca7995e329a9c9c1791d1149062c1924098ab136c2cb4c3788ae14f25d1cba304b62ec212ad391186e095462a539184b60964614538f877e0de21adc30906b5476e1c391da86530e1c194538d880e091415c83e507960c5418b86a3013f023404f8010a717031c4bc538989aa134c4374901810602044804ca5994a20ba9c3c2e301e54e1615c8e2305654e0e06382b8a703002c00280a8a6ff43046ef9154a6fb15d49915371801600149b8537b9ede1b0a9bcc58101294dde2068e3ea6eb103406281daa613161c98453738daa193c96c53718b023aac06081dc9aeb02f46ba536d87be15947ab936d03954dbe281817d0a754a86007800d25414db6540935d21494dae03f91b9204d36461ca93668d4709141598d910d4609fa559c57f1565412e28f904b0a354da62c18704a6cf0fbc8e1d1c303a94d962b2855aa6c715947df450f8aba04c4287536182c6466a9afc57f01a517d6030805b0021175636f81790a7916d62ea85b508c217d29aec073004235d29adc1e126b30efc0e653578b520e7c18785ab0b4642ea84cc6d921314d5602284549a8b18246a25353897a39146184ded8db237b2295c4f90ae214aa756c57d1d593c5e2be84fb16b11f763ee8f6e974f05ac0ba8096867f15d45d3858c84f3008c13c833f03f93c1622b85a909313bae2c186d70e09399e07e91349bc70e7c6f14aa1803e10fa54eceeb06fa082a50eca1d135218545164a798bc245a24fdcaa113f618ec54e49ef94f227ba033c01b0076069c03341bb825606ea6b0c02b1dfa3c5c7824bfd8bba2f7e00b860484c3079c13040978116025a5c3c0931ac12dfe5fe8add032e2f7a351c5c71c45128e0048e6689431a8c918449f8942128c5c3849f16fd128e25184a51a5112866a18b8d094234ba959ccd125654d460918d58a69f0e7478d4f6d848a3db29a6c24505d20ae27b6c40d1ed94d2e2c290f2a69315fc382534788161c2a588c3ff16214d0e1cd8de2a5e3100c59b51ad813209fa671c4eb21d11ce639c858c993f0f648b24b1187363c9257bcb111932327c11a8af696232c4458d822b19c52c4697882291621330e1fe90848e5b1cb48d68229045a085466151ada686085c8d653458c061bea393c72700dd1c1e2028706963b11942388b1c960308ac10a822d1601322e6458c93043e2bc29a1ccb5043633829a0c20117f13f561d38fd4a67f35bc961533da5d21e6a879c0c521e5) (ReplayFast.packedGroup 6 0x4fe46ba8f77248e0bd465a8629205643348a58f9704923cb42d1946a996b0344036924705ea162427780e08e9f15d43a7939c95db364c9734abf8f4e2c0465a8aec95772afc1108aba92473594923892307524b3ca078d750b1244dc27980d11755248e6b28922a93f172c20b4923a48e35d42c4913709e63ddc5d580d12486161485089229757034c63a8f3b293e2eaa04fc2490022125c04f549fa79e1c3ca4f8a0a97e32fc459681971841371e2a38f191b8e14da13fc27f1f2e529614285c704fd528e10281871d111aae35583caa93f02d4a4f409f8022027c03d54a18aae27d2a4fc63b1319439628086ab21c944e620b86a9227130de0028e69186d491e9238870a92f0f5c4905247a48e297283ac12d20ea1632a49c3ef292d491e923947b8e262aa2923d247292549066519240a48f3bac32182bb07d21b5c78693f70dce160c80792470d6651ea923c98b1446290492389fea92f0b3ca4b5493a926527642e871510f5524ea499499a9321c543898ab6a9273c34809949329371c54553549994d61c3c53354979ade4e72923c2cf273a0f3c923549589f63b7aa49c0d1175a520ea418972a69f121c00f848e86930c3c36f8407073e4d3c792834923f6385a861c5472185524635e85fd0df921863fc805710c1523e7348e16a58310f42e492c0a4831b5c3798603248152362268b5887e30fc41f5896ca9172b842468a76a23b1e3c39b91471515186e30d911ca9130fac1f689dca90f0b9416789fca27b0c3c36f8407073e44f2a42cf0d15514da62ac8920a48313ec2c186d724824da46c28536a90702d44f2547f8a7614dc0bb8ea0a5e71b6c979545f89aa29da9c4c5f70d0e43d2985cf330505397e0b985851cbd29d69c484d914e931c62d585a30db6318e36186f295c3318c570846126152b86638846f15c1318e6318c6908d22b7a424cc7918de11a4572480ba8be024400847fba8fe2eb23f9c7f310161fec0948848a9033ccc7e18286a8ff03645ab51ad848a46b2a3ec393071a2102a3dc5af0bfa1af43795479838e0a1414180271c5151de1498c42a8eb0f940e55465816a27e23edd47528ca1f6aa3ac5ab0b5a1f6aa39c16126cd51c63068079093151be2d2870920cf419c3854319863216ac10853938baa372c9c94f198a8e3c6285bc3c9216d51b60f791052239188e31586230b5d517ea2f8010a8d7196c34a4dbf892a36fa94ad21f2412123289bc4d9099e2a22695d1372529348e379833b0df52c7e695846b163e348aa34ce2900f529c626a84cf14e107c60f88282a4b717ec92d5467a4123c7428d5465863244e2a31c5a30d8551862aa8a98a5e713ec651841708724bcaa2fce291b2d51762a4807aa8b7372c7a38da09ecb14043564503801e140c7b2534f82f24d3aa29c17728a551662ab8a8aa8af133c529435784020d5a1dac3b5052d51563258df6a8a705b4008545193321c3c4cb544f8902146a806c0110bea4032a26c87d0e1e21eaa25c8e10e1e2372491c403230e0f94067911f000e248c5f746098c122172a24c427078e47faa23c00d000a05629eace750c8e1c1a88ad39d016a03b2686c01b1a1941d66fd93d296e71cd4856455da22a157483a8b7327a9511673a92d8a8871b3c86a5441825a0682131c0830c2a098a78dc39f1e3550fe0288397034550f69078e748f9705a409987caa877158c7df543987ae06fa9c8c4cf272150de00f81b8a86b1bdc5fe86fc9c574e04715526387ca498aa19c3ad259d50c61778f9ca85f0eb490249878aea261a8d1c20d0b56168c36191a2a257080414c912b0c721b14383542da25e50ae3669026a853099c13683ca8cab195486b5427828206caa0dc12100214e0e3de869aa15f0bd4a0d4ec187ba3b0255cc0511571400617a9000a0e3103431483e1048a0bac857907121ce028c855912d270550962b184db1d213a9e24385e91d4d4ebe79b8e010fc94a8617593aea23309941f1830f073e3f240c092a12232508e06391eca29702948a552618822161c8c38e6d201e4984871542186120d62a0fc4dd08661a6c3248ea6a83b0bd47fb530f8ab224fa878c4010c960bbc96c8e8f00de0f0c98790f10569506e3148e0ca83302d41fc8051059603c27f7cfef0416011c7654b1196224a7c9a152db881a4b6c9bb4e3187c217f435e81ef0c4e0a0c7c392bf0d3a00842578e30a82f40dc34e515da2ba383a7fec3df12f2161c20885951c0a4b3c13491f500ee0cac7fe54158bfa1a4aa09d3450c061a746c9869b0bc63f2aa08c4011b651f4e0fa8f3f0fa5503e1738e278752389a760c2f51f25025e2b3809708763b02899c5010b5d07ce0f99132a81b172421e45ff8bfe1a72983c6bf260d502e1768f9ca7671bd42fe93b30b5d502665186f50bfa48742d75407875643048aa86bf0b9a1bdc8d98e7526fe190c8698efc882f1b6c20b53a585864e929fec4030b0a4ff479d540582ea0282a01c5850306078aa00c6030df6493c70653cb88664f2a050c08f014200423e2c4110f8944c66ad8e8307820efc049808722614fb6802809b0ad6449409993eca7ff0c7462f53fda6ba077a9fdc40527d14fe617a924a9d93140c0be81391d914fde3238eeaa7eb0eb49a253f382d605d45c35131a2623aa475581daa6b33aa49ac53ed839a0efc75481db26b605bc9f68eaa9d53)))) (q (q (q (ReplayFast.packedGroup 6 0x2996a4c8a64a3330f3ca4b43f187de0fc28bac015153d33e62428cf8a2e3101c9ab514b82ca4e5a3eec5610fb944e61ec936aa1cb15e499450db8ab21632227ca8b089e131c53b8a8b14ba113c2668713154e2aa430185830dae1c1437986fb0dce4fdc3218497075d43362668aa6a0c30bdc34e4a4f94a6131c527503f8f3626e278fca5b099a294a227cf1f207e418438994a1115a256450583ef0dce113a830c9eb207f3c7c52e871315520fb438a86e711a6262c7758aa727ee190c9208a8f1482058419f43b587da0b2410083b508353c9e1ca83cf27413a161c7939e935b090c7424913935a244a78fca5d1dc31c4ca424a97a34a2a5a65cc4eb2605060e2c28ec91972024c0438ea90306077265cc5851d9239fc9ac81831d5232e2742c3d906124e6a73fc3e30296071a72dc86f107218ec4394e2d8c76296a65cc1e1078e51749ad44978d661af42d7424f892e093a638d28b292e396a011d2c9037d00569238f77248e32e47d4924719720bd47bd8e2d002a491c65c82f507ba35d47c98e7f0c0631c40114e7fa48e32e417a8c7100da30da716d24725e232e200accb9002a3ea492340159972491c17a8f7b248e32e459b83ff080638b400a92c5103a212c43a87fd264a21523edc7db25650c5e18b85ae9c5b491c2ca8cb89a93157c8ac4cbf8b061b9c1ba4cb9802a491c6ba944c98ef37c41b6836b0a7931c66f891591d0a1b7c1d18047236130de6288c43043e2b92371c6e3246109fe81580a504fd30861068fb70bc21a525f0d1c71c592eae1fa833e96b30b9c70d820527191f6e92e8e188f3b066c61046838b764862310c5450f3914fe123807a88bb007c00d851c889b38cc29c40a39cd24e045d54015a48e3ddc00a409f816a27fa00ad247002a01bc22e924707ba00547c98d7507520eb48ac80a30c06027c29f8023884e0f1c01186db089a1bcc29e85ef23fe3c3c3418f2c80472f8434a82850502196c01185a503f514fe27d860307ba3e4c6ba8585080614fca468be10fb514fe00780092486500a04fc45d002a028c92390af0c060eb41d483dd1f26027c6ba858918e214fc2b685850806188434a87db0cb618348e246218c42189c9288fcb21ca1bcc35285510796091c24c47db8d2a196c3ed85a52271028e92383ad075211741ee80151f26162403680a30bfa17dc3778b59084e30dc06883c7243e49f40704b5987ba161420190e501cf039c29d40a3875a01b41d483dd1f2635d405186db18e21bcc27d8b5909de18a4a244b598db61a6c2f28b590a7a16148db80e081474b9c27786290d2a196c2d28249050a0a0405181fa988b48841424be18c4249445efcca30de51176923801508ba01ba5d7cb0d19be088c65c445da48e0f7400a8f931aea16248ac845d01a613cc27a90d3084e0f1411086ef0de23d9492d422198f2310c1108c509757489c0c4445da48e35d45d5924707ba0054770441d8a8e15145ac4015802a491c17a8d750b12034c20e8bdf09e613d4869845d08664bcc2fd844d0df617bc246853d075a40fa58ac41721b5107600a80d1248e0bd46ba80d307ba162458a90d317be13d420e8be11f1a45643ac8485175e4f3c3878c35933202d45054be184e209bc5f085c124b611e423f841724aa39fc2a284c097c31beca4f86fc883b162492382f517be13d46ba80d3162a434c00a83dd07460ea420e83ad28962f84242848108f63c3c9018c710a7a1aa436886ed082e188c2e7826707952f860288ae497bf491c6ba82f5002a2eae0688baa95732ae46184bab975635245d64b15802a034492382f51aea1624279913717552ae655c8b15043232fa55cc22f20c129d636d8bde8d574684355822522e91aae61a8217188911768eb90d319450056923840307ba005421240e79e5614da00ad24714ea100c79d83a921420bd404f80150b0a077c0be8589238e054c8f284f3226e31ca00ad2470b0a100c0ef8f3b002a471c77c4015a48e0ea4850809f02ae0e8c53a845d0b0a100c0ef8f3b05ea35d41ee90e3223e471c12386ab1e4e1bc4377921f190214dc23a8f1f28962ae400a80e715c900566328be11862005463b4f2787520e8c8ac8ca908524a5429ac5350de529d692390a105ea35d42c4806d09ea29d4571805128953b8e0cd8ad0832306445724d4989b24f3a6a3c5a31dc533de2d385ab0c0932d6122919f00d200748b84abf9e4e14f2491cbe318fe16d62848c66838733dc0a68d470cd2352a0a6c6630ce2352204fd2471eee491c4918cb5215e180c22e82f51f3a3b049fc865d07ba149c068809f029e0ea4a0e9491151e504c9a283c707d246648ac84c524a20a148a5807d08f605340e18959089f0cfc0b089dc829b22b444c82cb0e49027e923892305ea01bc923892327f2034465a90af0c060bd47ce8ec11aea456429f8569029a16d4796809f252a433409dc051157d027e0a6856909f6113c22684730a361474651813b013d3cb6301848f089a4b9a2dac4fb0c063be4032803f0a7a4944376944f0d3914fe8ac80d10c06117432e8527151e31c48a592e7098a11ec2408f2d0386280c4ac857520ea27620e1c2cb19de33a465c8cfb038614fc2da4f2d915a0b2c7968bc4a5cf1a6c1b8865aa29743340288cd1161943365648f9791563cb605a8896996b491c49182f500de491c49182f51f3a) (ReplayFast.packedGroup 6 0x3892714c09907ca46140e3901f027238a48644dd7a06a3b9a0accdd702b127462678557215a150e83a89d086af0e441ab450d82ca1cc224ec081270d06ee3d187370aae13e409581bb0a861274286426185b209825e1c1dd178604227e6c0c523a64dd278dc2f128213b8639b903e96e7031454993751f9a0f0c8e94aef8c3242a48dc4a9385f22d9246fc6fb06fa0dec2fb910882ff1b7c20383e3073e45c418786b31e36528c36585af02fe3f7c8df91e300220d1c461c24b06590c961928a948e6301441c881a2864b1c3c549428d9516017e02f8325051a16148799246851b0c94146873115de3c3446187150e1e231a461c8df0e26230a577c28d0e6235d4a2547318b120c9414687310e733c3453247319aea0a342c4805f064a161487984f3289a424c6ba858521e6513400a8dc1010618cc0568b891ee61e6c5b98748851b234c1468731002a017ca2a83250aae18243978aef0b1a3b8439c4aef96e61eea397c72f13ad0a365778731064a017c177924b126e1e6c1468748a4a70e2ca20509387be13cc8f8805115c52bbe3988793802a272a39cc57314bd1cc6192858521e6017a1dbc2d903ce32621adc05515dd0c96469805f20260c941db8015129a20744cc8573099e155c39c90ac864b017c8098589064a29941db832506b61cc402f9253099e42b439a879325ce0fbc1cc9092a4a71c4c52e4731802a275c00a872f8e2626f2192c32506b6133c1db80151b821cc485685750e5e35b47078a3f0e1e2932398c3b7002a370426790ad0e621cdc3cd8fd7244d37066e089d6864b0edc02f82ef06b600547a1832496a3283c83a8a44864b2d942008ff7015a0c944808b5105ae275a192c32501060b5c5a8432591fe26a419289b286b70edc438432787aa0d6c18481e70d8a494c1934e25880e389247cc805010623e21dbc05f20260edc64545f98c9217e2104c209056d4bbe05f80c300214b9ea2a8a5ea4a325dc3898998991751ec52e43b780be10041768db300be35d41db94511aea322c913c9430e1e2502645c2ed0aea10047fb8d7519162adc517902d0e8635b47078a4d074649246cc8f3f13ae0b649774c8b8aea3fdc3878a2d205a1d0c6b68e0f23ee494452443b79316017c6ba9227128615d420082ed1fee35d42ab8a2f205a1d0c6b68e0f149a3b044eb8c8b076e0e5c0f39238a44f017c1fe922725cd4bce2ba9324a5cf15d420082ed1fee155c48892e7123205848ae84b30d8a249c275860319c60dc4379864919464c9449e52e78aae1b7c1d18f9307820df40af84b32482249a938cd6d1c1e2902913c55700be10041768ff724e2489a964c7b50f6e35b439b8e0f1f12283a938cec10dbe0e8c7c983c106fa057c8fb87510e6e49667c4879b1351489e5208325144548867078a3ea3733e243cd89aaa2b713344c4504587e60804938503394161c3c504405f80be27fa7d6c79b098e4ba202fd45900bd3dce30a89409e77133449a4f2da7d20f1c7bd8a7c9d0f1e6c04291b892c70f7c925896324d2113e160925880bf113c02f9220991715d417c8d7507fe1b7c1d18f9327d20f041be815f03aa12cc3a887370f364904494474b898e4df237fc74b1a6d017e02f8a8a8967131c19f405f80be1c3c553405f80be00544e588d3248e15cc2c687bb051b2dcc438405f80be113c17c8f7b27d20f1c53e806f0dfe0a3c42489cb14ee322c14684b29b4f07fc93844b387be49a417c8da704aa2fbc2599045288e3a1c22b81130d1a2b82645d2fb051b31cc14680f9175929f61ef809919163eb45f749ad898e133c431405f80be491c00a89370ae616343db873702fb1e6c4e5405f80be29f42c2844f08060fec37f82f9205242a47fb81df00de109c0af8385079a0a3c424817d111622fc45288b7135a23620bec57302fa24da147c4eb244d05f69918b79144d017e53e844f09f640cc02f8015126e0a3c1d486bf0dfa180c424817c851f0fec4e582430f360f643a18a411ee6288a0bec44f14fa017c2c484ef18e5017e27d90330b0a100c37f82f921523fdc8c381df1e76082c0be8ea900be212414788d29093131c53b405f89d6017c796428f851e249c4df8a3b2636286a147cc73051e03f47508687109129f622788d314fa00548ad4a7d85f2456c964898b1d820fec2b9893714822a640b0812b067e29f426284c7144629dc1d49412a2b7262c1fd89cb126e090c3cd83d90e8635b43c1915b23ee0c1c520815f07fe1b7c1d1837ca593262c76089371482456c0b087510ea61cdc3bd8f8914460ea435f86f70d8a4b161c8835ca4d70fec93552418dbe490293ec3dd05e63e4a928c3a31f261b7c9f35247899e21c2920c3a32689489e3018cb9208a4b9a910cd7515513c560418f148cef15cc4c6428d98a219dc1468c42a4331e6c47a51ff885e319a8e2cbad28ee31f2057c0af021146de30a88a4a09b18544a64f138c2a26ca147cc5118860a3c63e444d889a14da2fcc5f90d3535ce444879b114123de6b98081010623da6b9d04d100129c6040808311f52406480880f010a20c2439d45710b1219661a887284ff0f9413f42dd94e22192131c2dd04c531de0d58f12976f15f46b94bb5976a2eda33bcc7722b1053633b814c867b4fdc920432d867a0cb28d8c3a7284d46862d493d4a16f0f8485b519f87fe4f428a5c3f72295)) (q (ReplayFast.packedGroup 6 0xd7626690810d8a155c8548a9f0ae216343dd87b90e6a1cfc8af835d0a1a2464028849c87730204079435d8ae216343da8777101a215425981650722503c1ae883c8763049455342638e96049452e898b0aae0a342ba8aa7099a2a7c0b1858d067e1ed43db83b907620fe41fa8d6d0ec621347eb89b313c2098c99c8854909b290481e80b316b227fa41fd3cf10751d2e37081250aae0a343a58a630ae225dc41f8a5b099a3b842c6483f851a0494370874b14c6155c2ba8163107e133419f892107f20fd499189eb146e1e2c50a483f851a0494370874b14c6058c2ab891f1e3e15d419f932307f20fd450989e90f1628d23a5c83f051a2a7c2b88557109a215c3a5484d953e433442648779bd645cc885908a909b058c2b884050aae163419f87b707620fe439b893720ee1e6c92c882f13420bb47fb483f851a2a7c2b88557247a4bfc41f884d10af1cdc3db915b0b1921364b0902d11e920fe2b8855702c620fc2b884cd24421d4439b84cd0aae3cec7c48a20907f0cfc2c683f907ea2464964940f13c11b8609281ba855b04a4156452187b63e320ddcaa70e1e2aa204cc4110b0e461c73682f71f0e02641f2817b0dc251e2092c1bb024a148452e4831a07e2472290c52124c115b61ee90008a433ff414690810162190c2c384110b120be44bc8e6d263e01bc7789471031e3bbc6c486ed0ada39d43778521086e31dc959412594ba06ec1468a9f024a068c40fc18d18011fbe5cd879f816a21c20d1c4050db237ac7c683a300623c1c32383c122120dea092c15f02ca058c4b38031880a1b647c683a32071004e0d081a300260494018879f08911cee32582f119c51ad69fd8a5c8a870c3c20586d9073e3c1c46f42dd85f2359a147ca11263a27920ddc28f05ba06ec52e828d08064b3c1ef93e90c323e341c28a9f0e761ad49ab85710aae16343dd87b90e6a1cfc2a187ef103e04b40d081651499207e856884c8fdf28a44e888768a8726ac2a188308d6b155c92386b48ee7079c3abc201184d1ad62b8858d0f6a1ddc3d487570d6a2d4442a4757944e452c522473b87be100c2b492fb21d645b40ed43f787fa29aa16ec1bb051e0b7452e43278582059460542dd851a2a7c4ca82dd064e4c5c9949317248e1cea193ccad07fe413c9f487ef0e76133c40e882f10ea20f40b183fd1986466c3aa86c50e021dbc6d3934285bb0a3454f83df132a0fdc41f818d1252253c3ab84cf05ba207c42a884d0c06058c1fa838b218a1d443a987730ef60c9a3abc5570b1a1d5c42b83852409253e2ab894f10624c944da49299e360be44948163180124a64ac8963129d20fe1ef83a307fe48149f487efa6ae1d5e2ab858d0f6a1eec6b687350eae42b440f9279107d1d5e4a78831134602d481e43f7953e26542ab83f70eae4c0c3da858d099e207442587ef10a91d5e1d1873b099e26b4425882f0c06079c1cb8c9b1e7e1bf239dc5570b1a1ed43dd8d6d0e6a330c4a690ad10390fde1ef82f91f2601bc0c69303070a1cec1fb81231d9a15a43ab890b82ca30023abca0f025a29121fbd07d203e0682147c1bb07ee0a3c52e46b58d8e0594853463583ce0e5c5f3428f851a0a3c54f85710c3224dc2ab92590e6e1edc4b6428f88060a3430c8a9305f201bc213838507863f3414786350d6a290c4e681650eae24a448582010582015c86f47578aae2bbc3a3873f034204a451246b58ae2155c424858d0f6a1edc3bb873724b224448a589188c6b155c4e9893f148e4c6c51543f7837629741468aa9132a155c1fb8a9f14fe1634267881d101a20bc35a8cc287ef265417c83f70c6a359c8f146358aae29fc2c684c7098a0be45e1875721921d44661897d0c0632e41b8863497874c0c3a1925911ea244448c87ef8d8e45723abc55714fe163426382f90746262c1fe8cc30ea21d5c39b87ef24b2249c301914f19c529fe3da87b71ada1cdc661874ba43225321fbc2f913a6264c49f879b07fa1d0c6b687e723ee4e8c0af8a4707463e4c1ff8d6707820df451586c50e0618e4671874b14fd06ee14681bb07ee297248dc3e501320bdc7148e7f038e3d8c09c85451d522f0a1fbc55721524fe47608403153e50742b883f7217220348de891aa17342e49abc4cf10f942e62ab84b287ef155c85c84cf101a212c42a83f70d8e05948bb50b98ae2163425987b9123242e440644b38ae2163499187b9109642e450741bb851a26540dd8a9f14ba3b0479684b32653155c4cc8a4d10fa4c960b183f5099e0cfa259cec105ea155c259896b103a46f6267858d0f7242e639f850c8967155c0b183fd19860cfc3ab84c5099e26b43f788550c0646f43af41bb851a155c54f9325124249445358cc302c60ff43a884b325ba06ec52890b914294c96146899505ea3b048f18aa8a60735b43bb8cc312d6452c4b051e38aae478c3da858d248e21244c58a4119c6330c31c92e78eae1fbc3af51e39ada474e661898a92db491c2c648578f721cfc42b896d2373143440e48578f721cfc3da8d6d02c6383c0d1805110ad3cb617a8f2ca173180c53086bf180241b437e501f82ca25aa7c3c3e50132407a718cdff0d7a189c2fe81ef257e38c47c390b90f89446e2c38411223625e28c2c0b305313b863db8ee11241432639b9093a4b224da80fce6d12f2063c77781c686af0fcc1ab4e258496) (ReplayFast.packedGroup 6 0xb0e2c383ed082a16249e1928b0e2a1ce418580b1210223745248aaf03e62504362838f02ca15c41d98b7909ee2aac2b3902e83e70b0c16889d48307060c2c3841103e612f414683ed22be175c1da88a511160b24494909f119912f6272915f1bfe443c2fe86250d3a1e8458d84bd0b9a32a20c1c18305ee38c20f9c9791cda461c05e81351d5637fc1d581f294970e345254b178c762a9a4fec3b511c11f9e1238d968cb718a417b84e51f2a092458b865b0bb61a723c4c3b511111e0e1da88d28edb13644fe471d8032390a369c71d139519563c4858c8b5b39b40b48979261a161c2b59143261201e42a885050b4e16ac2d686cf1bfe195231fc24322710c0638a83008af7250c4eb902710f90c064ff830114450d4e369921c860315ec1808aa706a651ea1e8c3ab0d7e44447d086f70dfa0c4c2fb86e886a7161c1d58dff0d7a4724a36430190e2288c16783ed0af610542c483ab28f618fc180830b0162443c52489d50c720f441218979189230ec05983528c7f0eac16783ed1bfe02c435e863912f202cc31f89cb1c8e1db439b871da04e24da31fcef325563f9a31ec6bf23a115ee38a8aa724c251ea1d9c38f02ca14b43d787290f020eca190cc1d1f6e304a18ec4e5013a18a49da93aa83fb2fac18e8321193207f468544c3a4ce368a186c3ef267d0c2e8af8a6480ef1044058908112f201dc736430786120fcc38e84c2816f15ec1fc824307aa1e6c3a18d6d0fce1e0c8fb905f060e0c34185815f06fa1b14381863f0c7a0a4405b4eef89ca026c0874de1a06e3782770c6d91bd61bd4321864719453a36325869a9d0b13ac2484b7389d6123a5b7c56727c12aee2018b7284732aec10f823916dd3a061ef92689cff0fbc4284e7789ca49ba649c05d035a506a5e1cbc3192617c477b8f5916312d467298b5095732ae43398c909cbf30c47ee93529c533a0432f4e2782ce47840ec426186120804862816723c106fe1309123037d37963be876f230a25e26f0c4bd1bca10e49f24da78782048268fc009000a064a662c0ff12f101de03b8de0963703ec4bc4b038d0a02c2112cb1b198a089411d8b02998b33641118b3a9637347c58d82271989367e8bf8b2c9a3700a42204cd3966635341138cd299af01240c54cc39d1a44343614bf3800e41720cecd1b17e6067459a47a181ee25e230bc18f1c9d168694687a0862b168c6cd90f483d3011c0db413787824e3a05cc315026e3ed205bc24307aa3a1c40f905f0c2e07a405c80b70b41326e3c783b098ef0e9473b4c4587b23fb2613c4fb20952f9e1c48d9e978733847ae8c9296b30bb47134b519c8a3f7426047718ee2391a593c5a90c9e5112577ce5f20451e161e4831327091d7e0e08131240d0ef63b5904486b30c243c283bd0e021dec1ac40438812010a1ddc13f03910d862bd83fb02ce1b1c3af83610fda0eec7c74a7f874a4fcc0db485187a62142537ce8302864fcc0d94a6b80b2004251ac30f0f9928a6362815f233504d609a8145002128566f586d9074a484c37b4a13a1aa40224f5c87f02ce22120f6c1ed002127462c08e6d082242647868cd6936b17dc7e58c44935f17f485549ad8c963c1c36a90f48d9b1b3489749ab80aa232a4cac5610a3d25b697390c492c72c9c3c6891e929f17f4313869c923f0fb4164891e92530e3445f491f871a106a48dc3c3049643b23c3c78708a5215e184939890a348341c98744909b1b1c8ed481f810a46bc3cd41838306246a3ddc7bb0cd649123ddcc570cf6320a3dcc2c327511e8679a82868f0f4d542f28dcb056d1d8e100889c8c5b16ec31685a920ad1d2e36b93488e7717f42d7450da3ce1432370c38f0592484496246c99f32411234fc38b0559186e1cb82ad855a3e222ebc4110b0e3e1c736918712f243840c7928100ee02c2295c73f287d133695b91f9031512ce36c90d722e6179c187840b14dd12760008a5288931b3464f43b580022a2a0ded1610e610496428807f135d02664e18d3710d100060928001293500de1c7947280270b0c9ec4001824a0a340de8013000202c484090890c7200dc92389ff07da02644bc89cb076a02cc161878d0ed6391a01bd0810d8a42242ab915f006e2a7c2b8858d0f821ca41da89fe88330e3c1d840378aae3e1c54f85710b1a1ee439f8037107a14344f040378aae15c42c687c10e521ed43bb83ed10e22904167838f02ca0eca000c98b051a0494009803700022a7c9618d6d0f1a491c42483b50e7627fa1dac9cb07620e541c78a230a862902000ca9f1316131c262871307de4b0c0b187550ea635b43b7873f0e461e3488989ff248e212417b860319c61a741b886390c8e189c7e58e750d3e2f7c54c93610a56175c00087a10f0e1b241c783b487630f441f693a0806f2a7c2ab90e51315004ea3d81248003112401b80010172004c20c8298837b0494146947b0762422454f915f1bfe06f449b89ff139652247428a40837b17f4313849d037a24da24ec4c520c2491a0dec5710aae163499187b70e6e06f4958812300fa288c35e81ef07c2186a1d8d47b153e0ec449b89cb13161e6c36692c2876324dc889855713fe262c98e816314460d762a1881e824b049452e42638e861ea4853412584c604941ae93eb03750d761318557051a1b841d884cd06ba2a7c2b8858d0f6e1cdc2ab86192125))) (q (q (ReplayFast.packedGroup 6 0x1934327908122020abc2d780170fb5076e18d81a101ba103465683db0752108c15480b10375060630c818081bb037418d81a10c320c148448c8a83030ed49db83b3211227f206ec31b034210347fb80dd076a25e40bdd3b711a9037618d81a1081a3fdc0bd839f01ba0f8c5fd826523da0604844872f0c120b5c0ed81e124fe08248f88adb1852463c10c8c3a83c33c440fc890b0de5076e2b583e30d7a1ae419d8ec90de242ac25881ce81bb0c6c0d0840d1fee25e40ed81e1293218242c280dc82f70c6c0d0840d02f60f8c6e08bfb0c9242246088d4f0ded304635e86b90bf242ac15c8ee70bee01b468b4649881a3fdc0c0c979293105ee18d81a1081a3fdc4bc81db03c25264304858501ba0c3c0c0817b1b5e304432480db01c20f0c8e78f9f0d0e345a6d7d1710d7a1ae47ef8ee7206e42ac79440dd831e438405380dd01b613745aa443b8ace10ec0a88daf0a46063c8c044df8866137c2434ee38d7a43540584d3988ce34e2764c6bd0d721bc4855869a9d0f031427293268bff0f241e191050c9246ec77e85fe96732ce456a85291651391e24784911b563bf48c94e43a15643d26e0c30f081a0f8c88c86cb8d963f7a13fc24504fd353e485910307920c4c8a882b89823019492e91628ce306647714649a3f6477a2ffc62103c517e626e85f9206e17fc2ec42098c920822331d1670ce2198c3348d4c8ce335443388d4e8d47031420682e9048a0f847b6809d21ce1a8a604c2e9048a0f848244bfb881a3b2413280c723da500a485c5a70b461ba20d0c1a111a51fbe1ec8e868f2b3e5c3fc41a183420f6c7c681a10fde4c5c3ca47ef830627fc0d7898b02c6149c0c680d10fdd1e5697f81ba8f2310147fb910107521c1c32186470d1243f42d7463da66e2b522cdc8f51322327c4a641a18342234a283c1831131068631e865d035e149c4ff8183076a126c52e83ed0e2606842838f7d0d7e1e5412983e10c521e440b190850ea21cdc2cd906d031a21dc7e493511285166e604859b18091e460d08f7d07da149c92888f50a860f4c1648399031a25ac20d81650f222fec39f82f723711e560c189ff035e18f452e83ed0f2a42146b6878d12161cbc1cc83b0921706bc0b1852703060d723cac52724a2150c0c6890b12d5068638983ed0a4e06840b190850ea21cdc3ca835d12864694556479587da068438983b50ef2048c9ca838f0f2a23162aa87928f2b2ab42a18a4483430ed492889910a8625ac0b2838f03424ccc47a41a18ef23594091894d03421d063a083b08f2742143a9873f0ea21e8c9b0865b8d8a41f480d8385242d18f60d789ff03060ecc1da857b29320fe48428d6d0f1a297438a863d12820f4c43b891f149118f638a857b07f2526443b863c87670ecc462463d9c8628fa2bdc9970e2a25da16ec2c1182106be54f805f9f320b7424d805f035e4aec0c189ff0af61e4c4c583f90aea384c406879b0e8635b43cf81d68af7005424d8c9900bd06be7cc82dd0936017c1d389ff0af618f432d81af1fe210149138aa70e1e2f1c4eb465b9aea51347098dc08c7b1e5400a457b9f32060c6ba945085bb0b7478f85751f3227fc32d8fd5002a15ec64c929d10d218f449746d3926215d4435942d138915ee7ea857a8d9b1d4439b86d28cb73fc420281ba8c7b44bc3a88737013115ee77980150aea21c436686d288931d4439b857a835f0c440a08fe7010e024c5c3945300b206ba16ecf99051a3c7c31e8fcf20020be416e9319051a196c72388d3126e2a6452089cb08924e8a3d0caad0f42250a723c56709f60ea435f8edf0cb63bf497a479585e601ba31ecf99200227fc14680151c8e0ea435f863d29221e549764e47802a21c414694610aea44bc3aa876f016a0fe47a0874f098a0ea44e58a771c8e180c9a28639249e1a4a723c2c51c8d40066ba81ba8d1f17dc344868f1e5216ba7f6c05d14d53e867d0898c9fb34d740db4fb58d321a6c2fb90369f4318ec4c44f99953e3bc424b8c8a9f1f180c031848f0df637e40da4f8784860b047ec4f4189aa1d3a79dc39f2381196e1f0865b22e93c7e0c1898a892f1acc36b93f71dd6190c24b85af0bfa1bca78dc55911e93bc671a8aa69c8715d446e838f02c242348e18d6d02461e3481583b113a938d638a8a5c9c630ed446d4da3a79e21ba685c177026932661ed83ab02823fe45f783c51e8130761fa8167067d000e2ac83ef0aea1ed43db8d6d0e6e355c0eb80031ab104be3018b72824f0eac9fb907b1dd6190c24b4003a56204bc0938002982704d40dc4a9d953a4c125f5c7ab204d2de617c8587210201bc2728e050c8e382c377941689ef139427b4b0389b2288250bca2d0e1e28ba4d3c2d3058a269a225d1c7089524a68ea8e351d95060e0c18a22916b211c26a8a168bff13742ff48798c1e467a39cc56b1d9a4ff40e6418383061ce23e2cea70de51e8664f89d68c7f0b1431f47398c322972370d11704ee38422ebc4d5203913de04d90050f8a006c0148113160621e225ec31d09670f9c03b4301876a22d20c1c18314450b0e04e8629255a4eaa0c1c9ff060251ec2c38411030625e47369187017a04d4755805d075606e20c1c183097a0b0c0c18d65126e12cc1f683d309ee1c5484088dd14922abc36281650dc113de2c484150e710b0e0c182c3097b0ed41d9c71511b9) (ReplayFast.packedGroup 6 0x224570802b050528c636b947f1dd5252e100862786120e2451841f185ee37fc4bc8e6d018202f431381691d5602240f8442185e6423c1d68421078e252a2cdc3090b3508261ce82088117035c0454a3187ea389a4c3c2ef157525be1eb8da48b433cdc2d0481f87b2207a4a5c2f314f9025e002809691db002c476492187e63e1a161c4e50585245618e8e7680bf149c02f473987be1ce2489c5a32341068618d81a0835f0c6c0d747e781221f9a000c49b00010ed60ca83b491f3155483a48ef8a8a371a04bc009012d23b60078ed691ab23fc90d89a8918b03f48b548c38bea35dc00848bb9eba1bf244ec1e7144d225647c891490d73f640dc4831a6562aa2413cef71eba30f23f5c3ad036d00c636c8deb00620dec0ba87ce8fb7180c742468f80c6180c5b984eb0d1d1e961ea81e70f491f2e116822b165d1de61d28a6e8d1f1de43478ca88f57018c275860316e63a5408547a983ce25823d2c389245d1e866cb8a6b02151e167d089548ef3180c68b83a51c8d02e60b580b88e5f1394178864b1e0e1b3c7da465b8f6e1cdc32d47138c96403c2a58545288a17f481a8694898f131c4be46a38726288a0e0c1c1224631121aec64b1d1a0d742dd944485ab0e4c16a468f85e237c21c1c40b070519de4898a308c1342041d686088cb720c4529464fa42602c2324d1411b7518269078dfe82e305c490545ff887243522abc557147917660a185691cba147435d8ac28b5b10cc26e86031d4e4d122c2c90110d5051e81180c1017a051c0b993d70b09166e1c487ea8b0b13ec57743bba7da16b489283bb02d2508c75543bb881a4fc40ef81330f96152c6d3416fa1e64dd406285450a9a05bc0b48b871dae0eec00845438f5650e2263c4c712fd150677386108a670eac95c450da2764a4a258d42b21a1108e8628a4087ef135451d4141875605045f78ef323f24adc51a819323610f8e3da8d6d218a28ca1aec64b0d310d062758f8e85133c54477894a844336ac211821084130c3c8ce8e25026906062ba8676824b084415b40c786820a22045c081024900de0458037063606847bb83b3222605ea061d0c5117d022e01b831b0342030c1da808b0f16031a045c3e1048a3e540459498818f00dc1da80c7002a063406180c7006e45d418d81a104120bac88986291c1a49440c0806d02c6015c5694209806e030c063917506360684a4c949d0af6103c880816300a22b4c03690bf164e435486990fa818700dc18d8f770341022e207912d07c246b41f0824505d202740458c09050a5294061801082ff35cc4664037806e1e0a0b0c8bb110a1e6c44e4037806e234a09ec55511b1029e1108c50806f12c4063831b034232b40538f7d0ef2048c09e9251006e058438983ef155a231454f4161863606840638cad1efa1de4091813d24a200dc5308a6325460fdc3c940378aea05fc0b08713006e29320b0c575195a28dc1fa81610722470a09ec56b07c6103c32585431dd6403c7839101031a1b5481b90cb1cea17f434a869309ba14cc5c281cd18022b9463c84af25362592053c4b106360684104813d0d7e159c207864b201e3c1c880854b0a9a1b5481b90cb1cea17f421c86950a4613042e782f102a2230c053413d89620c6c09e81a08693135406442098a8212c418d81a125260d24104871325160fbc54f90e5258613143a88d6d0e6e1e343d0840f0c9644047da82bf0732106a104c31b034212c42a08349018e32b4286816306ba058c949857504121cbc530812b193e1d0c3a387a90e7e1e9432d8d868a1b0c6c0d08cad14c50d26656852728aa1cbc1a487130f421d0c6b693a31aae44f42864349995a515410486b3252615d45308c9f0e861cdc6b687b7274616342628a37073e45c46d786df206e0d2437a83c30bfa1a3c2ec4541818e12c418d81a1195a494478d840f0c9637dc8078f07220210ec2a585450daa40dc86594450bfa1af434a8693098a13742998b850b1a1edc39b859b0872148c570812312de3564476450d949a51545234505863632b40d044b58a82380a258c31b03423bc41ed8fe08497225443f879b111902fe28693a28117092c05f8495011601ea061c0c30f0910ee2b88986884717ac29e42219886088461b82151e9a30ca185d169056d0abe6aa865083c3387c83741db85c20b6441340c786360684063940f03b64224838826483b7031c18d81a103c21a8c206940f293244b412283e121ce3b8c3c5801503b610ec9c541e186360684063940f01b9076e206824507c2439ca0794990b0e02c48a69081225a18ac0f780170a0a4afc25a8286830329443898a84818f0c6c0d08181063606840639089027b32b464540c997d6436a063c31b0342031c89f81ba818f03242b386bf0636068420685891fee526418580b12202435421d843912f2031c27f813c81930c6c0d080c916b2076c0f0908904cb0ed40bd41e196b203720edc31b034203240ed934b2786139417880c5081a0abc1cf81e122d63a1a0f0c0c52786076c17884e526960abc1cf826521124dd40c78e1703c24a1a157c265211210342ff82b90c8a0abc37b909b216a005c34e42afa39a00148fe81e10695099635e86b921563ed20edcb59266a526206ec3b50765032618d81a101ba076c6459261227e0322104c9430e262482064c31b0342032420694990162)) (q (ReplayFast.packedGroup 6 0x2472001cc8b0006000400981d1006e04bc1f78abb03ae139418e8c7111a64b0c3a88d6d0e6e1e340b7855925ba459401189ff1352289c03e83b114fa0e3c507416f9212244479388fe825f00dc9b4816f0e5e247414788c0821b1cdc64d4013825e000c000810d034203540be855903ae0c741f3817b113225644a683ed0025075e001878282fb222c47a84bd076904be0008003021a0684097831d07ce25cc0bdc31d00ed04be001816e821b422439783b5113103760b2869e81ab060c4b04039878643d2001c00309ca00043978a5d00720e9420591211bd63f6c36c91d90c86152c2a2854d276603540ba8ba7097e40dc10784a081ab3c949de86c3206e172431040398072024c39784231ada1e349458a41123e27fa01cc72f0071024e39784e50b620432001c001253a15c406b809301aa0a2c1788f070c961c7c67186c5025e03741f7884903e216340018a98825f1c7c20782f102f5037606a864b05e2338c889800101b903560498001253a04bc890817d01aa075c94e8a4f0ae20f8c2c6417d825e501c890809302fa000494e821503ad07ce47f81e71221075e1f781d682fb0004049812f224205f4a0381f3042b13ac30180630922391434741f3a53a15c4527858c82fb1ed43db8d6d0e6e431433b412f8126000494e852702fa0bdc097821507de212419f81d702be0e942058deb1fb61b648ec81f30bb10856293817d025e0bdc0498001042904be17b84eb0c06018c0978ce30922253c9128ed4842b4a742b88a4f0b1a1ed46b690c514660e942058deb1fb61b648ec86430a964ecc0f9815f03aa0fe44ff41f386fe4ef41be835f07820f24197828082fb00040be860300c613ac2488f350d1d05f694e8571109216343db8737126e05f454541f1927a4cb448c41d790920cfc0b38a4081bb4a742b88a4f0cb61632049c09305e24224325911319c6131c06e417b8e26043e12689ac81bb000494e857111ea260c99e894c81ab0bdc275860319c6253c16140c59d721154022c0450211024e00080399316060c0f8831b0965000606285710b1200e404981a100023f3c53283b301aa4f8c2bd8e3502c628245338a2d01ba0e541e78123061a40ac0f940d5812600e40008fcf0766162453280c5034215c429380d50af6058c71a8aab145a04b406eca671b2228b206ace6d22be40140c78e368003024c01c8001076a512a000c039012603741ef80c50342101413492731d0218cc06e830100020ed446640018a4e000446e8899114a46dc7c681e7031a22fc0b38c0e812700e40628093293240cc7e783df1ff23d4c21083ad1f3a0c941e283e908061f3415f945101aa1c3c5178a4d13ae0f540f383090486185412f40d5956e28fc51689d50d8e059c1c4830681274cac77880398072024c7e78c8a812700e41da809302f60be4925889907be3e4c45f81670a4e063479680c503423a0404dcc19181a08541158c1521ba2b52049d2bb191600e604984f709ca026c06281d703420c7406a810f09be00e40d0857107060fbc24e908502c635b43c684bb141e27fc20c89a889770e549b3812d14060ec44e74383834222644ac899112d625844a6816524a60e3c3a0410f83ae024c27b84e50ad6026c06285270706024c06281d709ee139404d850b021d127645f88ad116e1ee4452410f8342262c4698a4115324bcc51140d5812603140eb84f709ca026c25d84df093a00e66f58fdb1f8e1a14272809b0c6e043c01c80d489bf180c272809b279610cc70884df007e36fc76144bb83ae024c27b84e50ad6026c0628527093a0e0e6f58fdb0db2476453e854d1f8e12ec34090371f861bcc35280050946083c1c1449d8126139404d849d0a1741e41e083bf078614cc8ab8ca31bfa378224ec0c503ae068404984f727f623045198a1114ae4bcc4b941d7812613dc272856b01364fec0628571224a3bcc7b19079200a0f041df83c302661e84059849d0a16262c1f781d70eaa1dbc4ff89cb12422902299c6d522f1142e4b989e51466252c508449d874a37ac36c861c8127024c3c1416f893a2302049c0c50126018c29984eb0c061f6c2478ded1b6a48246544093818a05bc6e18d5b0ef2050c741908704ca0efc04380931ca6152c27f870922de004402c81b90dde32a20b7c84902de15c4547858d0f6a1edc6b687a313162a2c54c8a77218a13e42178a410a160e946f58fdb0db2476435785d98c86152c9d9416f8d6a03142b88527030602c48af8587082239b484091310c8e461c0af81690d8a2a3c5c387ab109216343da87770f322902062c5d90e2a2a9c2ec816f018a2ab455dcf070d8a1cbc38f83b5117e22648ed803706012ab60b7900f0a8a3c1c36285d9018a35fc4c58a230e3e2a168ed8a408fa305ac3e845d9a6722972132c5d91d0505be99c8c8a818b4ce42c4816f266a099499a9339018a299253ecdeb1fb61b648ec86431f8e328c7749036818b0bc40628eee8073026c2728eef0072044a0b0d0c502c129be09888ce94d7021449c4a61876a23421b8c0c11d9600ec08842c386e2191c73a8bde821b0b0c031809d05ee18a4301812f021a1a5c0228ed50a4e06bc18e44d394ee134c55345b18ace027431485b1063921264248a8a94a338b452f4341a366018c3ed8519068128d671689e4811325e47369299018202f40b48eab0356) (ReplayFast.packedGroup 6 0x24e4bb88c114664bcc52b4003800206bc511800314ba004c36b86e71dd60aec32183c5077e0f1c1f4833d02c2024c08689e1121226845018309070e079c4b7410d926e272c5208a99070e04349064161800206bc0b082f7126e290454c83290d5e1bcc7b289b482c327fc49b8a8b13964e94520401380022a7a001c001000641e41df82bb153d000e0d78a9f0b061b5c9fb8eeb0576000c78c8643077e14f429d8f630a0607346f8850124d22e1c2d780590bfa32a2001c2bb077e160c0b68177170e07340e3854703520d04518400183aa058420082ed1fee004c0018a170002000c0ea816103ae0bb47ce80132896489c134945083af10041768f7900de0f0c1d18fcc8027004c0ea840f05da3fdc0eb8a22802738d40ea81d7081e000c00982ed1fee2882009c1d703aa000c0fe8013145a103c8609155220241fc2e68a1283fb00dc516401383ae07540018aab09f2004c5248deb0db20e943268a2d1fbe1bda009c1d5266a000c2bd80130ab24dcc0eb840f07ea059c19f8ab50d8a4b6451684d30c9a44041d591290b5d075e000800303aa075c1058215051e4cd4176831b0a4e0b0c1d18deb1fb61b6493e8f932642130c2a585450782057c2518e4f03fa484c27e86f50a4616fc86a41fd863607d42ac857105ba4c8c15686730cfe07f216ec8d917ca2292161c1d70416290406e88d2851f4cd4176831b0a4e09341d18deb1fb61b647c993210a9615141e0815f0946393c530828f242613f42ff8522851f0a3c90b850e851f156430d88d6849b28fc06e88d0842b38d410581d700060ecc816812901ba1d1c39f8a4922be15ec1cb907c84170754a05816083af000449b401384161c5400941d5800606ec0eb8161042a000c000915f247a0e8c6f58fdb0db215142a6824d13fe06842b88911116e25842618559076a058c1fc81d5067e1d4426289a50e6e4b2c25f424d83ae08548af8001126e156446989ff263a262a0ebc2150342075c50681d70a4e08540c1818d0342058445b816513fe10148b7934083af085400081d7049a098c4538951120a09a60b185590c35098e48480dd1159008e011826101ba05f444c40dd8ab20372126c1d702c2101410a800122de0934011c8bf1232008c4b5424d8a4e0634100817d17f2059444c41d782c2101410a81a10006000429390a90b0e4204058910f1cda4364362815f031e18340fa8d890aa6075c484861b1159075e2a9824d03ae22fc30d891883af154c1f9826303ae45dc46c88a50ace2f1c466426383e61d5a126ca3f07e625048bb88dc842b085400181ba842b058410a926d1ea60f04018c3a1080a00c210ac161080a3fc451181611f3a0bcc20283ad22de3fc4000821504c624244f08959134249ec1c481e7049a280a131ca41075a1cca130c8f504bf05f448c421582c23e741798405075a45bc7f88215000642040588cc51636436468085a503ee2ae210ac003042a06ea126c7d3185508560b084051f3a0eb421283c100620584001821513fe10147f88003132e28b4125c17d147d08562028ff10cb242a4887897921b23e741d680fb0b4a07dc3ac420b8006000449a41d784c648320bec389045505860018ef08047156498e400380064aec282802281370c241c4875e8047000c011831d076a4aec469402380064aec0008571013613ac27283b5119a222c4528023119502de0b1901e813705f40b08003016e261c04d81d7144507c6301941e83af15647c487431ada474c2ac898d02ff058c30d417d80060be45b281610002000c05b898711ea058c95d8527031a0ed448a81f31819058600182f916ca000c95d809b016e261c44c88bf116e0e2442b88e0816f000400182f902fa0e8c05b81d70ab205841ff8f93078205fc0b1861b1445075e0f981d717860e5c48841d792120b0447f417f876a3c6c47a89611f120e5c094861b0e8e057c39f837d034a426c02b8cb912f902de00192bb013605f41ff83a30002222c0b08899116e02dc17c8915116e22b422788a4816f23344fe88ad016e22920bec1610136000c95d82f90002149c0c6817f122a05ec0eb8f1b12d605f406e896082f722fc44c88b70712215c11588ae82c3000c17c8a9306e2082c053409b81361654001409b83e215640018a93080a4aec17c80010ae2026c4c3872f021e0ed42628160813707c42ac80031526244c95d80010ae2083404d84c509ca0ed40bd816182c216320bdc2f9016225e434380fd2565026e0f885890a4e000c549891325760be40008215031a05fc48a817b0496058c2ac809b0c362832125c20d0496251c4ad844f12a1092e2ac80dd02ca27fc16e894482f7149c0c68913041a05ec04d88bc825f40dc097409b82ce026a0bdc88d1122223c0bd850703ce22320bfc3b5112e22f486287510e6e05fa115c3f904c105863da87b71ada1cdc0b0824a842b2a4c489840525760be42c39081016237fc5bc89791cda382c03794710c2e1bb40978d890b8a48aa0f8c00315264aec000821503e20c743c44215880a4aec17c89870e5e043c1da929d098a221443f89eb175507c60018a9300024aec17c85270f122de448a818d111205f40ebc163013505f647188e711d223940be8326821f1c7c087835c82fb079c471417b85820804644416f8d0e1bbc383412f8d321a74321873a804715647d640138002))))) (q (q (q (q (ReplayFast.packedGroup 6 0x214a0fac1a31009075e00087fd03ab00e4844915f221e37fc2fe8587002a101418d8001038f0eb4871800703ea1aaa0ded31b1159068e36481cc818704a412183d7072e0b040f3861b0536035201cc0c3002a101401c82ef1d1e05c61e189ac827b20cc3fa80dd100100e600080151aea2a7c01c881d107205f442940398072030e0d180148073005448984050186192c17780391d1d030e00a8d75153e030c09e818d037a0054000859501a210148b78171016a2e945cd816313d612c43b141bd802a04f46ba80db153d04f600a83ad131600546ba8a9f018627fc2b6812f09620982097c17d1361036e0978954818700541ef84051226030c2b480db027a3c1c325900f05de481436786ef02ba152c6eb89ac827b00549958d7507be030c06d818d0876000454f813d12aa05c60b880bf13b905c6068879524ae229a09ec12f225e1d4c39f813d02c650fa097c89912ce048e1848165037a0d5a06dcdeb07463e4c3448ee0818700546ba843b153e10141ef932b1226048c783864b0e3e0bbc90286cf0dde05740879037098a2a3c2c683b50f6a35b406180da8247005499583df024600547c6895513ba27e497988aa824700546ba843b153e0f7c9958f8d025e162c4c583f9024604f40968792827b05f445e41238246233a097c0db0e9e155409e8123817e291206dc89711f22612052c2f5215e029403680da8117022c44a4015802a00049308a5d000221c400a812f0e3e048a097c015025e404c783843b02c31b14469898b22ba2902097c01502470f3c469898b13fe0e54a49409785d63682018c3cf07260b7c20d4015800200c400a94550dae32fc091800105f60c6c04b41239dd6190c9fb85830c0617f48998a30812f1bcc79f8e18806307140188171012e048c9b48a9f1466420436290890ae20584058863921021b146ff85a30b4e42242c684c513ca04bc10081cd057e37920b0c1d50f69048e54f81c702c1025e09181711482420436290892332000404b883d0b72258a04bc39305be075c04b417180622a7c1dd812302e2071e78386c5038e25ca0b8c0310776048c0b0ca9f146627940be897282472a7c0918f070d8a0582091c171131500c60e28031153e048c8448a5d21021b148cc8001148207f441e891f206207320fec3eb07260b7c20d81d78f1a07563bb89ff039b0e24a1041a5a48e2a2a091c12322263c1c36281a5150a071e7dd8a32834b00044b589490712071c4b94123834a05c40e6812313b507360be8a3282e30c6c0008171107a2154a3e822a82e305c416f93a8834b4664000881312b225dc00081a51306207486788f4838f0fac4c188f5213e25320e2cdeb0c8647641d286d908161c7c6f688df0bfa0c5a0d2c3cf07261d320b8c3cf13c20e4ca494123871208ac4f2403180022a7c018908922263c1c362812310e6058652091db1315048e520800106120e248938949061215c4893899b0b1a1ed43e08d6d0e5243144bb8097879e47aa018c001153e00c404b812302c200040e241618636000443986a30349048e2b8812302e208041c4816119821b148c8820c812f00040188385012e06940e2d24713e906960008873079e21c4a49898a812f00040188a9f0ae2025c09181a502e325ac0b885570e9d0696000817d102631420b8c00110a905862b8822b2842266c32a877e812f00040188a9f0ae2025c091d4a10b1a1ed46b68959218a277204bc00101a2048c18d8c730d16377404b91c48247000417d895318a100c618d8dff0b0e420420881df0b4e17f488d90e3223e25e40b48171000e01e474186a7079615441f281c505f6254c0fa8c2917ba00c4752410d9ca62df40e440a7a6e61504a2240979b8608346db85ab0b46318a018cef919f62c341198c94802704a4537400398664ffc5f14001800600040dd40038006004c95d828d006e00c418e89a900060be400992bb051a00dc48a803100de0e147e789110ab222dc04b81612579025e009800325760a347e78037122a00c4619831d05f2029c45b891109ca048c095889d23ca025c74c8f80806300c400192bb006e004c146891505f204341cb902d025205863a3873f034a01347c0410d8026000c95d828d006e0c7498088a48063004c00192bb051a00dc48a8fcf063a07cc61940018062000c0868fcf1aea000449f88db006e28ac81681290e8635b40e389d302c2281c17681d70876264c7078a4707463f6c99085450a9a128c7278b510c69071e00080031aea04347e7893f0062236c01b8a2b205a1d0c6b690a924fa264c9d18a4682c300040018d75021a3f3c49f803111b640b43a1876b261e10141cb82c12636079c5239239074637ac36c8639204900c600184051aea00047ce83ad1fe20bb42128a07078200c48b78a470e6628aa086c0031aea00047188003080a35d400092bb26563e747f882bf05e60bb449f8a071522274c12187ef143a090c0f3881e8007000c77840d5a40e4b4204dc7f10fb1024e1ea81e70135000e64580030002404c54f4003800600040d7809313fe03545158575051a1b9c18e8a1111a6283c4d4838f02c1024e0018001035e004c1468f0d0dce3bac18e86390c860cf4049810d0aea234c1ca81c702c227849798a02838f273c97989b282c30ec4938878c821b00040d7828d063a22644a6895912d60e541d883bd0f19) (ReplayFast.packedGroup 6 0x2292061c93713fe05f4021813d04560bd476090af0c52308406e88bf07ee030a06ec00100da03748c488ca8457068c3a3873f0e921d9c115823f83fa2292115c3d702ff0b148da4043827a0c6c1d692f1232e01bc1e083cd057e010c7f7817f03e624641c48827185505fe18d817f1342278403f838903ce2d4a0bfc17f042b1ccc4d9417fa04e090c03f93c082fb04f4000817d02fe45d410a8959121204f400a81a30e8635b41158a0a842b0c6c10a888b11ea07cc2ba9419098a49bc619421583461d0c3a38d6d0e7e4e7444c81fd82524f4a0d1c5591a6e40b4452417f8346256448480150ab205fc1fe92dd115905fe2ac817f115d068e09e81a3111623d40b1821521a1068e09e8015063615640fe931d03463b040bd41fd913204a481681fd0e8d068e2ac84b1263a22920bec13d002a00040be8a9f22ea068c4ac8909047e28020d1c55f027a00540d188f512324e743a881f5928649ac47f41c79a6e48344e741a387ae15642af813d03460fec0fa896b129a0c240e341f58ab204f49ce87510e6e34dc4e541a3802a266409e8015000211249ce417d83ea24240fa813d0ab209040be8a030346143c26a86af25be27c2120c559027a0f7417a8b37215e18a41e389f1050a082c03e854282fb00540fa8959075a04f40be823f9342409c3a18d6d0457027c82f417d8ab200044d190270e861cdc6b687b7218a082c4f189f102fa15720fac13d03ea4a4c11588f521a21d446b687b5041608fc8578926847f00544a188ff124e0b140e9926b27ea180c26e86391232426c349422ba52608ac2b8823f129a264428783490d5e4b7c4be423f8962434498989ce83eb07d447a823f1d82097a11fc13d03ea23d436690d083eb04f42ac81f504570f7417a8b37215e18a41e3828500fa50e43a187371ada1edc9ce897d041715c426a858c83eb04f400089cb0ae212c431f86130aba0d244be41d5874a42d437d417d8c3e426c8c894088247000443a40db80021ff201cc79f1079008e0008862802b008c00a8ef08047008c05886392102457c9f584050002036c01c83dd22ea05f40ea8f7709b2161c0fa80c3024507d6362831b117e22b416983f3040207343be876f03ea0a5a0fec73f27a507d61208299016649d201cc0230072036c8af93eb1aea00540008589153e15c40be81d509b2234c1da80c3123205940fa9293127a16346fd925283eb457c9f589191aea2a7c0b288ff210202c42c38e0b21aa005c18d864f03ea171c0fe807d047d07f60f98e5f09ea42f430b8c0c83eb10e42e78e5325f248fa0eac01500464fac6ba8a9f01b6457c105403981b6008c8af93eb1aea005454f817d03aa136401c80c3126d00e645f88ad111200e445241d5947e28240ea80dd126907564448039114505f6000880d03fa1ff206dc023002a000499740239aea008c995817d031a04f42c481d509b207d40008a9f080a005406d8d9905ce09fc1da84f3117e22640b382e3182d036e000916f01a2036c04f8a4102ce02fc5ce820111590856295875283eb05f46ba8023153e4cac1ef813d063607540fa896b1132253418483b502ca0e2c1ea87a90e6208fc2b5873d00fa48ca0fad32b148202fc46941d5802a265c00a817d004628fc6ba932b153e04f405f88d083a74e7405a83f90ee106fe1fa816726620cfa0becfd7004503be0778f5103a5008e0df800107ba3a3c173917502fa48f4011826313c105f60df83dd1d1e0b9c09e83ad03aa0b9c15f800122ea04f410a898b09b20eb42b88d750636034404f817d03ea27820bec17d1481085620282e722de0eb4000813d002a08544ab89690712080406893cf177d08561d682e7000204f46ba801522ea03449e7821504961db210ac2bf0ae20c6c12589df03eb0e243138167234e08641138b9f17722f2c68f921e83ab0afc00a81d509b224dc4c585590db237ac18d809f045601f410a86d91fb637ac6f686f70d02176c0fa8f4b194508ae6af943883ab00544c486d91bd6005418d81d5042b330c37b41d59fb6153436c8deb057e37b437b86810bb6328c35d860f0c0a07d4143807d03aa1314370913683eb15142a59209121a14720eac725141106fe09e8d75002a2a7c0df81f503ae082c49b84d903a9082e126894083af10141d18deb0db22d947c682a51ad1075606188d2837f35d454f813d03ae07d410a898b09b206fc949820b183a24620dfc3ad03aa1c1c70286c5241e1b3c2a680a70c2608ac0df8fbb123108ae7dd89b2837f0f5c2ac807f037d085650a9293126e082e26c81a3153107d609e81d7131624dc04f84d90ab21ecc4e541d7802a2a9a0eac64d242650f437b41c784861bfa0dec03b0315068e2b892e9241904f60008870818715c4991403987ae409c121923b0e85005600a803925e2030a012c2810506173c1238025095e02a2061c13d002a35d454f803922be02c431c90810d8a42247fe831b018606f40d18123920e048c48b41a3910222140d18882837b0004844915f221e37fc2fe8587080a071a061c0151aea2a7c01c915f016218e484086c5211215640ea81bd205a03743a1876b13ba030c4d841bd8ab2075c44d81bd114d075e45081a3117904f600a803925e2000400a8d75153e00e4844915f016218e484086c51ffa075c0ca813d041607d43ff420b8072457c00081fd81ba)) (q (ReplayFast.packedGroup 6 0x6bc02f801507a2143410580a50ea61c8c4df93f50d8a02644d98167214e273a04cc043027a00dc00a801307b60e9c90289ff273a35b43da81af00be0f44286820b014a26fc96f86bd0c064fd47c981d5057e4e4404c84dd01a902669ce87510e6e000404c40d5a13621e434940a5827a004c02183db000200dc1d3920513fe4e743aa876f016a0fe402f81af03a2005412982c5048612c414a81ff02820f4449e80a5279a2462052c3ff260a28a46f140438026288a00ac043002a400c7a181a08087035400989a50086444c4ff404380260354021808f134a0a2c180800100460344052801481ab008c009895f008600541ef84050026244c06a89ff1e0e192c177871f021e481436790f502de3b9c0ae86250601035604780430026384c06a83b51165035600a83df04a60b140e986391c0a15140bf87070d9e0004011828b01a202d44898013206e03549d684c5167a22d206ad0371745023e00980011095010e99580158026023c2ca8037134a023c0118037002a004c6ba8a9f21e227fc4af80130085023e97f808e8193059c895408f880a2cdc00989a50026008c4af8013011e27fc6ba8a9f00860052047c40505de50bc38f8170808712c448740158002004c00a8037108d00560008d75153e008c2028b37002600544118811195a1e44a0389ff10ee1b1441583f9265a2092011c0132112060a00acd75153e005400081c51032008c3a987230026000442387910d8a214c0b390a710d9008e00090c510a6004c000871f10ee211a00ac3ad1aea000496980132242501c3048841100620541fa90c502ce1d4439b879b108a16b445a833e8027004c00a81ba80270054645804305de1004064831b0002023c00983df24963e4c01180d5153e45d4146856b02fe036c30184dd0bf21a6c36886f30d4a0f2c1558e1881b70c6c1ef817f249604bc00a945f030223e454c40d5811e010c00980d525421e0a06ac08f0f06010c177808f0026492c1ef8f930192008c18d856b02fe037452080bf1315008e00080db0246207497988548027010c2008b37126e008c0649293011e071c3a3873f11a6004c9e9402381924a4c047804305de1004000880d01b6048c1eb83b5072e186c7b0815f00ae008c85785f901aa0e8c9de40d5a5260004406812310aa04c4184838901aa079c41741618ae21632064c0150192322a097c00100da229446581e705ae0d6a064c0431e86032206ec527031a229444c88bf03ce0b5c0b38c0a819300540648c8b1eee010a064c0151916010c18d800105de032454f80dd051a0584406888b025e07cc3e9806d00a22bca0b0c13d03461d243a387350e7e08fc021828d05de04bc09e807f0bae29da097c5f90d6e475a06ec9370086000454f80dd015a16240d2813d02c213bc09789ca82c31004a1783c120aa0f0c1d682ef27ea483c36886db1c8504be03f82ef05ae2dc206ec2ef080250bc1d6940107864e4c06e85fd0bee2c5432290f481bb1bf437d8d930d76493c855815c8193023c3c18937008604f429382ef0ab2068c39b87b7041607c453b40c3898a43a4424408fa862010a041c5710191010e00a8c8b0106023c1da88ad075a0c6c02183df1f3a0bd47c6926913422f9c4f04043802a020c04783b5115a04f4000804312b2242406191751d82278486283890ea2215c39b921b13ed030e0418909011e0ed445683ad294204f418d8001015a26840f38d3700fe030c3a38a9f0eea157c4f087a507121abc45d8b5e8187020c4d081e7027a023c1da88ad29420c6c69b807f0e6e1edc10589f125be3cfc5b04083811e0ed409e831b0002030c06e83df25e249a409788cd114a133c04181e71fae30c45a68fef02c247e47e0412f81ba50cc06140dd81864bc404780c3076a04f402188cd1116486c89180dc8187005404783b50636000406182f522ea3b047ce817a8187023c1da831b018604bc45283ad1ff2428c1ff91a3042904be04783b5027a04bc4668e13113104be06183df027a023c18d83ad1ff2428c1ff9269234604bc3b9896a825f00549ce8e130ea205f454a40c3811e04f409782c501862a7c1468001027a023c09782c501862a7c05683ad0abe35240c2896b051208041c48b6c830b0054000939d1c261d44369817da4d628f2097c94d06364e743a8873711aa270a061d29d07aa090c06188f505124f0469b40c38962384c497408f825e023c4d0812f0636030c1ef856b02fe4c02097cd650185023e061856b07be04f418d800102fe04bc39c8ecd1b521ec4047892928663f5c7f7816113660804621416183ce1dcc56b8051117d04be18d80c307be15ac0bf812f153e272c09e80c3030a05f4469857304860b141ea83df0002079c1cb8051039e0e8c56b8f0f230600fc0b0853c839f0fec0008af106b201b49208a4082fb04f40618185002a00040f3817d00a22b5c8bd8865177506161d68f9d224a157c6a48da9057e01f404794530fd6013488a873312d504be061831b07be15ac0bf8f8d260204bc4a6417f9ca62df40e7417d802a2382061c17f121205f400080c3153e05fc8ba813d002a4284445831b000207cc1cb82cb00a2061448c8201047a07d43ae4185a142061471e83a324823a242258f5915e105fe0be800101862a7c8509175027a05fc0d187470e7e07f4456417fa14208aa06ec3d702fe) (ReplayFast.packedGroup 6 0x3c2456f40018002279a09ec0010e2d04c69c09062825f15f46e24119a1563b9c15c410f8c06180406e811921021bbc82892f7060602c434090d90c1e1044957810f284a15fc2cb8f6f12f2274424291c7248606e40ad832d0d42329457b4119a6c6043c84c85fb0c02037410694250c06414408c412387a61d148d2411981ba426408c812f1032426406888530402048c1818127002a2ef2097c0dd1079049e16682c910b5048e84c8e09156635d420283dd0c721bbc0988a9e823318cc17f8ca50232214c1008cbd059a0b044164119815a0bfc41b883b104223dc16c8b76821f046406b860101ba180c08790810dde4bdc52e410f821e048c84c85fb0c0203741068603024e265c05a80d701a2035c1658201177a0c0c17f8ab3080a0f743778faf177e0e4446941278246046484c85fb0c020374106860305a6049c55986ef01ae35d454f8e090c72101455980d12132080409782ff07ba04c67d788d3069e05941c88320825f080416990591779049e06b80d10606520c87c4123a132290208cd0991482043c301860101ba521c06b8415060642642fd820d1af5022e06b808a821f18044ff80dd81ba04362078f4881bb510c80540db877e3c0a06ac565216103260008aa28187010c044cfa7126e029c2cb84e91f7e15842bf90991f66030c9b88f71082239b44bc9081016233146e690d902d23aa407c86d50d5239c42d2860f07960f9c1418bfd004e2bb40448a7313e2286c51d82d1040204c45f440c393162a6454f8a2324f6290205fcf5508aa3ae490081b0814f2aa43888fa6814b367c0528d4108da34b2052c4711975028601c8a9f01334d94021408d8ab6010a041d0c70b5d00e60008039200e2a9201cca2300723fec02193630aca020c84e8e4d24ee165c2a584e104ca4ebc0468a5d013221c405080a5014e26444268a44814f262c42691ff147902964df897d27de28ea04cca5d074a0e4c62f408d8086020c52e80391c9a0f947de82eb011a159484e936315522904426898a811b101c1d28175196a06da041ca5d0086159484e808326c602343888098811b21f455b82e50119028643e89d705b6023204fc58125b5026651f884d132d023652693a91331020e0218565074a49dc2cb854b011a050c0418dc31d0614740dc91f91dfd023602192770a9a0e942b28039011a35948928c55060a026489a81b9036e4d74a1a86570c5e1302046c043074a15947cd808d021a0c1404f80a107260b7c62440a1860a029a04fc305014102661d293630132029404f83c31ead029e16a882e814b0e94203809905660ae46ce8d9b1ed61b0c37c8377036606dc09f8068814318cc53389bd076e299c4de861514a902367de8d6324c6023400688c2813f44940508069026606e204cc407040a39f48ce408f8796046418c8d9d116100e60219007144600e495780428107050c3f283a5017250140d94039807225640688015175900e60418043013200e472692770b2e25f42a580d120b213841328983011e264201cc03901320f3c1c982cf07da35bc86840998086020c40e8e4d24ee165c431854b01a20054270826510d221d4047d3af085e2f32041c9ff0072010c041808f01321c444cb4099816a49dc9af80d1162e2eca047c04326c62aa2041c039008621ec9b1805f8e2221f201cc9ff0072297402f898b07be3d4c1fd80151f52290418481d9249a272a02fc9ff007229741ef805f132e18ec7a9859b12d5017e02f803914ba0f7c05a8f53162e1d84520405f807229741ef887b107a18ec7a9859b10a900e6418803880870004552403994be4d8c0008a58806f0f841ce8e2504120c3c776919d03d9008e40e905912b1005604f8038802702d44044001802600540008023131500060008013a936004c52e40158026322a000c0131916000400a8f0726e61b3c01b84c5008640dc0d24043a01e153478386cf0c9650540534037802a3c1c362871f008600dc0938a9f037e290200ac13d13fe02d400081d101a22eb2009c01503764bfc02f83dd013200540098a1712c247d40c1405f811e026400a8013142e258402f8d7527d6020c54f4099802a004c50b809907ba4cec00a8013142e026404789ff059602d46ba8a9f273a1d543b787530ef6032491e80c2813300540478013142e35d454f805f013222dc05289ff017e075c061c013141d029600a8013142e35d454f805f013222dc0478575273a02d44d38d6d03a61ed431c870716061b1425a858c813300540478013142e35d454f932b01072444581808280bf004c4d44015808632b40d08fa90026010c65681830342017c04c80010282253409e80150026010c6568183013223d40d083db00be0f4428683a713fe06bc1628243204e18fc03f83d90e921cdc30987350ece1edc12e820b03ca02944be93f50c064b7c6db86b922a21a4c8598c9c814b14840214099808600dc04c8fa91931026605280c3013223fa061c043027a00dc1ed8013074e481402f801507a214344ff939d1ada1ed40d7816101aa0bd4760804300260f6c01b83a7240a017c00a80c310924fd496f86b922a1035602182f51d8204f400983db006e0e9c90289ff273a35b43da81af00be00541e8850d04161d543b780b5215e18a451d8161098a1a641658201246d026609e801300860f6c01b83a7240a27fc9ce8d6d0f6a))) (q (q (ReplayFast.packedGroup 6 0x165c46280a7031a15f42ad854701d60ad47b58ca8849b158476e8f6e84971004176842707863fdc03793b91b663dc412481570ac23f4c0c690510f0e3e9c7d98fbf0b2e138c4698633062a346c97186f1118a2b844b28c028483165c07e80a683af055c0c841118482018c0eb811084930e8c176806e8343094c0d08584848f091c9ed405f90de017c42e42479f0600a497040f7944204a407b424180c613a40894227844e034a11ec60d097d07962328b3083bb30c4667876515f9065e2388d38813b010c0ee8639013a02c404e858103ba065c7d882f705d20bcc15f8209073209047b781e5047a24d20f2c1e50c762a6c091893884830fb40f2409d85d20bdc0cb81dd013a165c08384e913de015c572409d83ba18e40cb8fb1013a0bdc174857f268e1d2c7b7934920a20dd40c68597020e2ff40538c3d1e8a32a211ec3d308361e3c39b8a96847708745444227a21a08560878f3c83bb0774262859683bb077417b82e9042a31b4632910d020e13a432f8adf18d208cc11d8227185a31641248c3e842b165c10a84e905d20bdc8868107047a0904123424984ce09b41b18fb6848f13a453b424188de2b9211ec65f18f1085610a857f05ee31d4083810509c613a45758b5d047a11bc6418bfd0e0908f653684a5190a09c461c82190466311c8358c82845709d41e5421585d20bdc0698c7c84273dbc0ab41dd83ba165a106c5470b21077627184e91bbe041c0cb82e903ba029c28c8029088216fc37e86f306da32a20eec4e309d2377c082810703ba065c7d8809d041a35e421f84410ac217242c98fd30a96063428f904b216e0f849d3420d8052128c734819106de3f4c21e8df52021077604e85810b2e041407f84e309d238fc0ee8e411bbe0f1c0bc84090b4235e47e9818e83e7347497e8d0e832f02744694179877e4522064c20d163e11ac58e40a797c62b940cb8c00813b010c828809d05ee0bcc52d809d01923ec405381e905ee0bcc15f8213018628842be81f30ab6151c10a817902ee03ac115853717fa08f4570823f9e6632a211eca7b12f639fc492422b9bb2115c2d585a30d8614d210ac1b10a7614e4900871a84270ba40f480a7013a03241098fb105ee0eac9608a83042a03e48d440c985ee032204ec09d0085082e388899883fb15f429b85470ab503e66ec8f2b001a00140db81b10756056a04ec2e903d2029c044809d14ee0bdc0fe80f9153217cc2178c791bea4c547148c6c81f329dc17481e9014e022404e82f70c72082c07c863b1551082e17489fe81f315fc9a4874b01f22ff47c5820b15c10876546863b13e507f617481e9014e0224545809d89c602740fe4215987a39546f88f3315c1084e271809d26f207f60858bf303f9083658f820d08da117c595420d9646119c693420b8b4210f41df946e841328d452889ec814f0bcc52e80430ac23efc05342058b2e010a0ffc561008507f62b180951f8e15347e241f58a923afa0f4d069008507660b58412828f016402e810301fa51a47f640f98afe0f1c122824920ce3d2207bca21025a24ea05ec6bf25c10226021865d14ee00b407b81e501f23dc4069937926e2051c0f481f308aa02f47208597020a041c7ab808907564aa45708de703b2331c6988293179907660ec8463166a2bfc1498acc83b32ca46878223199502f69b880bd01fe03ec3ea81d9011107ce8118aef01fe151c71741e9805a03dc9bc814703d2017421f8f711f22437432e8a7703ca0b4407c80d303e607d475c8f6720464dbc75441f599de2f0422f80fd19e507ce6768cb70c76080452141e9805a03dc9bc814703ca0b449b88a7703d237646fa81f1a3e62c320a3d131028e4dfc04441e981ee079416881c180ee33ea07cd43b01f105a65868cef08d233ea07cc979017a39b40b48fed1ee24a6420885811ede1c2c86c85970b4a10f432f8ae081ef00b452e40778be629da016d05100ee07a4854802c81834a34985402d805a42942cb80ff1ef500b603b92cd2142429405e90f702f6055c0608df50b2e03e407e8f5d0059030603b92cd1ee2429405e90f7205203040f280f7087a3ccc00f85a30426165c07f931081ef197431980772142429405e90f702f6055c07b85970df603e407e86f3207600b207bc077214205ec0ab8f710cba3c3406990a5150237e42cb80ff01fa2b844f7888717da19d45fb4077a14a030454081e51ee2160432e80f71c122acc84190d90bc638cc2d290510c323dbc66181f70c0a01dc1d686fc80ef186403b915f031e01ac988841f193903de7b8865d01a642940bd81e50c324b349bc90a9038224dc545863b0cba18cc4e5861501ed070654d8939151a27340e08a2481ef0b1c0428d0901ee2e4a0f6c4e30fbd07a62b184e31cc107967b889fe83b30eac60941d781ea21aa0ead16903d208420e9c2e71395073e3808c7c838f10041ed830f0d960d1a019c29f006507167ac8fdd1eba3bdc11241bf89a21da20ddc03926ca2a7a0d7cae916b603645d841a58c7a306a0d1cdcf055d0686480807f126106164eb8ab70c2a2a520c1d04d1305060647e8f73125905fe0b1816512d105f6270869c82f74db4021417181860eba0b7c5bf0b8a1a720a6c14d038619b433e8d5282c3323c10f8af482bf06ac649415d890a41920a1c4830fc1050611b821d045208d46348c3f185a) (ReplayFast.packedGroup 6 0x32bc2a5857f041e0c8419c81cf0506036490481ef08550ce600f8245057a0efc20381792902242c2154321874a3b62107cefd0641057e0798327003e010c0d6805902be040c0838aa10882377c17b85a30a9e13fc7f682f1041e3862197c0f30632010c25c84f0864f0c9c18e81ab08fa1bbc194ccaf153d0c9e18e80f3064b3ae41844321860a3862184c30918f100c65108a8900621e3c39b921b12810c760d5804301e60c1a18cc0f3008606ac0d693bb062f0c1c75c8a9f195e1bb437787dd18f22a841844315803e070a184cc6f055e319a183c55b0a8e3c647b392d686071bb43ee40f38086393405080f3123a028418380f3126a1c4449c40f3809a010c050806306060c1c184831518aa165c2628317151202048a387490e6a0b7c079431787a60b940df871115190c5652d804d008602840318303060e0c2454f8579035631542cb84c508f612146578c7905c61b143328a5f07fa1c0c3f687350772294a184ca9f070a21bc18a830910be0e941d5884f10ae210a184c3d307de0c244374315900e1c44407430780c60c0c54f80a1060e21bc406885907a60fbc184c38505c2106c3c68d6d218a0e9442a430794ba0e1402180a1126e15fc6e282df07a60fbc88e841a8607010c0d583018afa165c2c9847b22890bf62be85390a8e164a17dc2b712a50bde2b0922c85e702145c9428587c20a12132c54904c90bc69778a1882bf3fac02140a180860284043c1ad0aca072c1e087e50206021c106815e824f0b14093883485df06b40d58043024216040ef840d238e3aea090c58103be0f1475d805d01fa3aa4106812085d311bc53b405580aa29da027c04f14ed0b6e2658a7685ab135c53b42d388da29da168c46914ed0b3e2338a768577118c53b42af88c229da156c45f14ed0aa62388a7685330a6415742959ba20a5212ec39b04b9089e344822684e3091448d408ba0a2022a060cf370181088e20a80c2824f0b2c09340f581ea1c720a1c5bf028500b60168042842b15943f2801b1af907c675c92d5014907ae2df8d1a82d3128c727402394ee07c46fa8168802b005401141a18086404c3a581a10dae3f4c2ad859703fa3c640248ea11bb61bcc7268cc28343068402141d3855a34420d7d2a721f906862c186d721323c340d78d23021e06842c7820d146223ba0d0c6d7035e348c24b810f034215dc27841af9aea404c24b81af039f0bf404e8302835f0aec1df83c5202642642c181af069a0d1437883751c3106be15d83bf078a125c3a586d7035e46fc10a86fa835f0ce4379810f0bb637ca0d0c74b0dae156c0fe90511b0a3c620c4c24507ba10041e540d98ac60a0c5a784be8117022c68c80d9031212340cb84db0a31062608b8df900921bec1d683a30752071c0c492cd02ad036637e83ad07460ea40e381a08117180c0878d190116073c7ce86ef1b92346406c861903a503663758dc90dde346415483db1fe24bb4393840104e207ac068887101a606bc57280d91752088c5d240d9a79e036435842a98dde372468c81d3921a1d620e7c6010dde1bac0e381cf0dbe0dcc0e982d10945074e1ff811702a60f6c6b383472852440a0e7c1c7034218640c6948f0ac2398c23f9494838f05ec9b28fd70319022e04583ad07460ea437881a102f64d9416741a182ae185c2b08c268117315468c810f0c02180c37b8f3905b610046cc8fd1015a06842c08619214a165c037937b0c663c8c154923105a632440c28a1d03a6079c650838901162da43808b668343315416d84011fa2366405686f71e72346408785fb0c06045c0e385971f3a3ebc23c83c10c6607f416a80051a3e0dec3e781a1194a416c56041a19b3210047e88c81039e06820e3c2db08023f4416782e91c2e0b6c2008fd1059e0ba40ab86f71e72071c73442e99cc611e475642cf89460b3a16ecacb158a085c56342db8bf6442437b8f391a321d6216cc63b13fd0b567ce8f39080236647fc8faf0c6633341e18f6f1946153430882a50eb10b4e6528c9085a3186496681d6859f045c0c68fd71622054a029c05314ed060e0c18996834318cc06b818516b629c40d042cd9bbe4aa48a985110d82110422e8796829b1a5c0a6886e809717b4025857d08b506860d089c4859303247a3869a858b0b7c16242c785ae0b7c4db42c585c60b2c4f442c388aa3d540db91fc834b06e40c888d2823f2dfc33881a48237046c08f82c084cf47f413342c18362099a157cd211a2619b467042ad8f3a2cb2155c78502c627ea052c0a5092229da14dc4c914ed0a6614d829919b90a6e33e86691a290a663338ce4852f377c79984a70fad0a5628b8e9505650a3e6b0828280af015c53b4197891e065c53b428d80923b52144cf710085032624580c914ed0a1e5708a76850310bc53b427fa25a00da073c0e70df509d6914923484db19d43378c5282fb18a40be42698afa3fca133c0a711a509962a6859284c7128c1c042618ab63ad20e1c441170210fa0a6c1c3029a19e43398d0284bf0194036803f090d097618783ff1539044627481108497035c050424985d636f20f2d1c71ccd075e0eb88d282bf01640af4197a51e065c0f28b2884830bb47ce8fb305da092c200842707863dc412488d304ba0c546ba818d014e09048b5425d81ba4ee417684011fee07dc46990510496109c1e18f710492)) (q (ReplayFast.packedGroup 6 0x6dc0d28177022e07541508dab017a0a7c2d585a31e2e178437c80c70d85045e0218fb30ab650d407386eb020e30f2023c04304fe07a4023410b82661f92023c04311a609240db8d1f010a3ecc0e781a5022e4bbc08584e9013a010c0d28fb3286a0d0c0db8249022e064c02387588447088c110424980863ecc1448085039d090e2d28439093106060c088fb0c2a24ba110c08514b904a649e8129043b289c09589108403014c57241139e6e2a8408941e78dbe378a0efd3051d264d0a0bec39f0d7e4922073c5450a8e039a0b7c2d50ff1056612284070f1605620b2ccfb19d20abc677414f877e39ea0a1c4e70085020e7e58082827715f482940e18dde32ba012c205004a087402140cb97aa03265d08529179d02f66e48220804b02f416d8024817b032416f8a54804b0394113802511a6014c5714025844e039406488d300a60384065813b075e4a0c0128a9f057e32347c28dab1cde1bbc59c4025a5061afc2b080d7057e02f427d814f292a091c0f583351ebe009410082c70d2a29c45a0413b85be032406b84f101ca050c06488d300a6089c15f81651bbe37d4946843f0d2a00148e5813a82cb077c529414385be295a070c0e511a6014c121822715b9032e06480d709dd032602181e7044e0afc27080e101923d1c9df93828193035c15f82270196254c27080e102de090c0a1822701c216ac87782bf01ca0ebc18986b902ca032477e82df05ae04ec44f41658dde083435640cb844e1384070824301ca0afc06583af277e05f43de814398b631741678adc81970afc2708ad90c7205f42ed822701c203949df894f153e092416f814301ae4efc54f8053044e138407080cb15aa059416589da82870ac40a1424985be22e416588a904ae41c4463896d112505be7da89af02dd090e07288d305be0e4451940cba77e4254065416f85921a6c0b790aa844f035c072806c843b139c0f341df85022c82072cff505be2972070c2bf01c1030602680191e1500e601c8a9e8003039410e80010182035c11381df2149089e16f80c105962792072c21d0002160412580c101ae0afc84b80e517c2037a0adc32d02b508760608ff50589039657280e516ad07de17182cb05ae267a000c2bf1f3a0004060c0c103ed080616f82e305ae26ea0fbc2bf1f3a079e16f81e680530c240149436818350c402182bf018207b616f81ec8183165c9dd8e4d081a40847c88245052a4b340609389061107b616b89b883cf0b8c52d41c59cc6010a088c7dd0085033e2be87d68083034406780411501024e08882cc810b010c7d380431fd62a2c04981c5040a021431d8043013a0be417680d3020a3d6c31989cb126e185417940938086382417690990afe101438692ff01260be404e8227221a07dc8348633043607367898a3c838b0be404e8633008641441768185038a034c0e68d4b020a3d6c5c989cd14d62a320e6c29b15190716042809300864144176809d148609244e68521074601dc51281c503ce32c2049c04320a2021417c82ed013a0d44049857d03423f4c2cb9159012a041c31980d3039a06140f68249043a2a6c10d828104023bf466441ed8402336a0e6c63b04023352049c093005a262a049ca9f010a010c04e82bf039a0804049824d0486185455481ed1515090e0218597008602741268085057e04142718242849b271c7bf89cc84873d6c121824d150e1fbc499424d84863d6c7bf8a8d0fde24e20e6c1670af2010c04282f905da0274126863909f2034c55992ff0d8a14b43d687af0ede1e0482281cd134909360428201010a010c70482bf1552024e31d8360810b0be41768a0900860bb404e824d010a07b484c8f7f25fe268448489f513c2280c04989d8810b093417680851415093602183df04fe3d5a042c24d05da241c1768043010a165c27189f4810b010c828849b0c2a0a6c042825f04ff04142cb425f85f2027431982ed17120b646f48b92849b0bb404e899c8493092431d8fa70085092602182ed044e3824554420f8e222a9a104cab114c61c4455741ad835a0be443841ef84be02920d6c1ad03cb4eec02141df8b2e139c0f241ad85ea2a2c0d68a7105ea0be40dfc0ad16ad06b6021817b05ea0be47ad81bb256e47e472b88d300a24d9454f818b15a63f5c05b415f80a62b4a0a1c64521f504861ed83a70e4d03ce203827e81b30bac06d8248817f0f747a9404d875a010c0d581ad00624eec72683168063010c0d581ad0062013475d812105de44d2026c031008606ac1d2804d003e02fc21f84430ac6169c2d18fbf0fc60bf43748328817f010c0d581ad176e3ae454f8303195d013602181ad049a036402181ab035a01344c889230dda2a7c050cf190ab5013601880f306120eac0508527017d00c607980d90142010c0d581ad009a018403183ab06022a7c0a18c550b2e120423d824d195e1bb463f803102be23cc40d898f13020f4c17281be82bf16d45f140318b0239b40ef809f1c2a017c1f481cf0f7600c20a1c3ab0286205c475897512ba0b8c1eb81bf18aa25c20a1c5811cda027c70a81cf024e082462b40f3808603cc242859681e7010c0d586ef01e6164c78c847d065103ce2be92d50651036602181ad064e036437887dd02850366021859701e60c741938eb9003e0c6402181ab208e399c0af84f11d8e2a7c19784af094e) (ReplayFast.packedGroup 6 0x10a0b8c1710085042e085804282cf059c02140af815e010a111c2230085021e0438042862b0c5402142fd85fa010a193cfab00850286050804286434b5c02142f785ee010a18eca390085033e0678042827704ec0214319a7be010a020c0410085024e04980428097012c021408b8116010a097c12f0085085610a8042862f4efc02143139b5a010a188c99500850996132804283fb07f402141c38386010a186d0170085091e12380428427084c021426984d2010a120c241008508361068042821f043c02140d581aa010a06ec0dd008504360868042813f027c021430ba4ee010a181ce4b00850c069a4804285f3371402142f5a016010a179cfa300850bc684e804285df426402142ed9566010a175cead00850b9662a804285b74ddc02142d99f06010a16bd2e100850b567ba8042859b2a0402142cb969e010a164d0a500850b1e84b8042857b4b34021429b9ede010a14acf9b00850a467c8804284ff3e9402142778fca010a138c59900850986717804284bf3934021425b9c12010a12bc57d008509362bf804284931604021423d89c6010a0a0c4e10085044e26d804281af164c02140bb8b1e010a04ac565008501ae2b18042806b013462f804300d60254026806300ba00c463780351c9631cc08982ad18cd00d6021803109da399c08180351da63c8201ac04316ae2eb40388c6f006a00c462880d7061205040b38c7d052202ec39587c90b6e18b463d406b9d16010c0318597008600c46e5806b1c3106ce0d9804d036106062f8818105a20ba4673423599d20ba458641c185c20702117c0430bce158c711823d0b5d068e02185630bb6068a105c0430ac2519a0e3d2eb008506ee029805e835b307c611850917b505fe9b1804282f725dc105899681df01e457240ed8bca011622b8031007e011204ccae518de0aec633407d813230a403e8b0481332bec11a93c480fb085c1178af88043066c06b80430496234c0108099153e01f40b1806d038e2b4a03ec0210086092c04c88d301ae2a7c0cd817b00da3f5c0e3807c811f01dc0bf407da03e2b52010c07d008600841739363035a05ec076407d80863d6c010827705ce092c469807d26c606b415f819b01ae05ec9b281c70b2e49dc0698a9f098a15bc0b1808f01de30146038661107d00867eb802081db034c3c28c7c811f02d407690d08043035c0d682ff0802010c7ba8f5b004215949b183df1fa231545b592b723f209c4195808e8337010c06b80510376234a03ccc5f03363002039c07900e636c209bcf531d8e04da121c8ed1fd905f6900845682a30d4c1d183ff259a0f6c35f830f260e05f40a88b110dfa0d1c36e8d2b1e21074653889c100ff01fc495419f83a230d405a819f13b9088e12692e281fb00c407e830a83bf3da46f38005243e0e7c0ef422189da010a0fac24528b60aca0efc30f0d1a178406d9109277a34aa0e6c1ad00dd06566f8844c830b1efc0ef412395b6048c6254181960e2c241578b0e824f049c170886e82eb4e04914818a82e3158c74e414580860514242868702cf176c3028f6b002e021a0a2cea3026a04fe274804280d71f8c2d18eb9007e007475b81fb00d60c441328146826b34bc6a682af1a7504ce6948b2d057634d2091c2bb1899045e2978f8a815f15f493b80ae810f4d24086910c8063021c54f80431f6600c2083ca8b0c2a272a042cd1b0a26168c121800b08ad00c601881a1010a041652e81018e222aa2018c08514b6010c9b289410492265c07f803107de0afc5558399024503fe7e98042810f010c7d98086813b012471d8190810f0404043809d0c66073463d408781fe4f0c0438031013a0afc110928b07320c32080c0430afe0254110809d01fe18cc0828527049200c40ca804321320634023808702c60afc0808c04820b010c2b287e9020a3a42080d2c30ea21cdc9458181061a46941c78a4481ff0afc0188087008602740428a5d1cb20c341c78395141e288484c8711145d021e124898a808f3dfc021403180863fac4698031008e021c102810718ee088a07dcf8b1d6a3d5425540c7874a0692043c043010a15940438f570fca042c1e0813f1f660e940e7919d25de004413288ec810f29fc02180fb0202041c02e80591eae042c0fa8011078601ea023c03111a6011c02c8107020203ec021809d041a07d40438fed026a1f42043c39d061e01ec50c83c7078647bc0d3918c808f234c018839d036e06940ba816b028a04d410280850086041427681cf04ca0bc2018c0470086234c018820509d2041427680ff00861f9409f8f5706660f0c1df809d0c663a0c70081a9010e15941248085039e4d8c0998bfd0ab64b5408b80c70442060c0c282090e221b1c65381671392096c5a54133808615941438dcb04c20af2018c04320a205c4023804311a602147d980311fa604cc5fe80f903f904ce0218fd31f6606841d58085006202743198249057e095c0998221030228740c283f110a21c445554257810a00c404e8efd1c0210f40d885a31bde32a20b8c04702e2234a126cf7f0de61f744858d1a82e302141d581710441083e1078b2905d23492107c2d1055e2c820f4d05100850736110820f030904ce5998d2f05d2353208bce010179031e0e68a3e817b2ccc69782bb1a75011e02188d3008e41440218597008602147d981cf020e)))) (q (q (q (ReplayFast.packedGroup 6 0x218402989aa809f0c1446481ce805f018c0438dcb18d601cc66c802f043e013c10d82251a063ccc9e3859d063e0b5c5fa8b9108a63d549aa8eb51f1617446128bd7042e321c1aa811500e20592039cc6b010a31ac9ee825700e6070c003800508ae3c142d1843d0a2a091a043c063164a2cec2df85df010a41cc22040858b7e4b546ec80050886033c25381c480c7018c599407b80d6129c08b406380c631aa039c0851c01018e2f880630f7e334a031c2a91a86095c14b82331955011e018806c808b13ec95a4031802e0812016d1fd17e1005e031801704fe08f4110813f006200b4769801f208e11041338662805b09fc0188045005a08f4110813f0c5a00c413f87bb008b011400b8063047a08840a28d47008e373a022c27f006209b40fa86130089018e13f813f0062018c039807b0192048a03dc017012604fc01880ff018901ce031827f006201cc2df85c50cc501ce09f823d0882001468d801704fe03fc0d282c100e602241d2807a80e708f409f8d1b002e1104002800901fe0b040ff82f10315018e0498031021208f4110813f02ce1f0c0318ddf0185018e11080ed027e059c1434017844204fc00b8167008a088411e813f0c5a005a022c27f006200b609a86750cd6354200bc27f006200b4031801701da02bc0228d02802f018c016813f047a005c21e827f006201cc05780870cea2cec69982bb1a7d02be022866b1aa5021e09f823d002e10f4031827f006209b40a24073805a00c462940638062005c03187bb04fd00b609f823d002e10f413f8221006200b43098d47010e018e11e82211b0500b613f813f006200b4031814501da19ec0c040638cde09fa016c27f0062011413f80310cf619946844017806209fc11080631b3600b402280170b4608f409f808700e6320a043c67b0cca34249328ced05d20abc58987e319e101ce3358d071a061c049328ceb151a0a0454d40458cc219d43378d04805b08f401880930d0600b4083827e805b168c110813f0b7616fc00b80631b3609fc0188073048200b47ce804511a607f405e833304c60aac600407380c6041413f4017802e08840318d9b0219018e1108063010e024c018824d0e160f1c1df94a5015e04fc00b827f047a18cc039410d84fe00c43dd40af8b4608f409f80311cca1f8c7c580af08ad01ce0868073026904366fa866280c703b40318221221a04fc08680170611018e110910d051208f409f8df51542380421f80051d42021c031834f0581099e0238d9a83eb088409f81668207372c0fa40ed812604fc0764063827e018a022c093027e0112049c13f0206024c1338257066a0cf2064c66b01910cf60498103027e0ce2133c093020604fc06b809503fe0264133833995ca31e41748c6684cf376479580f904cd032669e80c91a610cd696a8098812704fc11e809302060b4c7978c788127024c79b4243848624e2199c27f0062315c11e8221027e00c433a87bb0c5a3212197ccfb161a0b44677432d89462d52195c23519f50b4e57282d118dd0ab613d81c527b909ee6fa843d154210fc2d19073032d04ce099827b16420ab45944293852600c410284f100d602fc2f085db0bba16a42d185ab039e0c140fe80d705e22a7c2a58caf065a0264169832b03521bc4188432d801601346b8832d116242ea17bc71114b9032615d8b34817f0bdc1498205075a17740fe8d950bc2176c018815d063236341678f77017e2a7c064832d8076347c03440c9802a032217bc09905260eb417b832ba86a0bfe32b81b885ef00c400f804d1e16195ca1a42d3848a3cbc2f085db24ca4a947998007000a05e488342cf80620bfc39384011b1d0a4e348820484f704cc16782d31a4909be03580d6806b095c01a820384060812135c06b0119090e31d8906842f33645eb82931aa5080e046806b09e1076617f826f0a7d05c62d790ab0a8100a60b88029040905c612b803b007e0c842a380d68053013462f804d02e201849c9801d005236ac74586aa805300746178061272600a453c8217188100a60268061005105c612b803500d211ec63740919dfa3cd40488170838329d40a38abe82cb1c643ad82028237095c2a480ba8017001c0058068816b02d44f9410b89f60c7207ec0310609030e0188e18812703fc9ee407b9a3e064c21f811b05ed018e0188f9d00b2065c1108a5d154e00c40e0405980b2081202ec28118cd016601a854d0a8a0164081805d00c6399c085824280b301ec07e804d006a4b94110823d00b2018c12b84550a8a00c452d80c301260c2203dc22101fa013401a92e500ba018c7338257049a15340b381470c0a17842ee807b14b600c415b8c5f178232045258a050d8e277a0a3c5bd002e1bda07ec03100c608f407e822102ce18b409a804d25ca051a03dc10300ba018c733804d1d5e0dfc03d816b1fd9051e1708a5c826b33fc3308cfc81fb013401a92e5020601740318e67044208f402c8249049a15342a581351a8e373c0b280fd1c420cac75b922304f609ac0a3853f03b24a12195c0310e5903f6110823d1a8e00c407e84070c164d343184165809a170c37e4135809a00d402e8063047a016412b8455006204d40b284410653172437e4135806a01740318221047a016412b8455049a00c403984411b36198a039c6750269010e0398042860f0c1c021415182a2) (ReplayFast.packedGroup 6 0x6cc37e8f39046230ca014c02900d6035c1268aa9003e00d600582f7154d00a610280310211007e10280e5005200d402c8039003e044c05c83dd03a206fa05cc035009a465c02c8f9d00161c9c17380d10205007e05f801f005200d475c8309006a02fc0268328803f02e40148035017e045475c8309063200d402c8f9d003e3b1c05f804d0016363409082e70232178c1674121806a01646c68103802a2eb205cc0bf022a01ac01a80590052040c02682f11b1a0cc406b85210242152c576845d017204dc01d81a716de0c747588d9682430f1c1e18fae823300d402686fa817f3e7401a804d005211f40a380bf1e01045601a80590213002c27841039f3a00d4026825b05da400c7f48ebd06460f7408c40e5806a01644384035875a040c01a802901c9040e1d68102806b00d400583ad1f3a051c0dc81b701160a4c30240338066379a01ac03508f2081201ac5df005211643f54029801600a40188202805304bc01481e9075a0422014c00b022a01640148447009a1bec2ea86db22d200d409081199dee1aaa01ac115006a01840268029088e02342a3832102da4034850800b1f3a175437d86db22d2099402c8d9901a207643554035822a002c01a4115875a045208bc473038d045613581b7037200c40058205011613c2086c243126904267ce8205001613c40ae81038372022c0db40bb820607fc1d5907f21821e5c24080ba820743040a483ab00cd03e612f806303e203e2016c25f0062018c00581c5062e234c13d810701f200b40368082805b018c0058dd91d163cac01640f984be00c4031800b00da04ca075c0630409039e901815281b3021c5a2409780c6005c2784063802e050c04b800b00c503360298860812f050c005809680ff416c0668a7100fd033682d8a71138502be7158e07015902861698c78812f005c7ff4069806201a414a4083814a0ab40cb4069840a01ac018806d014201a446980970cc2020c63d8c81095212b45fe81172915025e0188639039e0bd402f8053012e2ff45984069814200c403688d3006201a42568c7b0cc203344374069815e19ac330806918f502be018863910de014c0578bfd060232043808a6905be2c32057cb0f01b2522a050c03100da1994057886f11a20284066820f046a0366162802503da101c08140cd80a612bc58680c7858a0a3c0f640af8ba600c403680a118f6181c24d81cf060a0a2c12985b30c821f1a050c03110de18e425680a100d20b1401281ed080e35ac081820720ae522a050c0310c720c14869862b012e2ff420b8f8b2915025e31c81cf05ea02ba041c7010c721b141808aa880d30cac8208122802701c4095812d11e2004c481405d971e48545c140238b9209c478e87211df612fc772400b84be002c54f82050106050402e8ed1000e005c6fa82bd000a0334348868d1bbe3cbc14180091da607ac2df800b25aa008c03480c7032501a60da86ef06cd008e3488687002e039c0118069024a254a034c35312a6101c08c405d840a020c07380a100d2081404186870d1a002c00b8039028203e409880eb01f2002c102801700720504098806901061a44343868d00ba363415b80d916ea0954414405d840a050400b886701f2002c01c813100d2020c34886870d1a0a4415e82db081a29e467c809704aa017441540eb800207b46c680d880d303e4034822701430814041869118a101a607580f9014208140418691002e216462880a1009a081404186910d1a005c4a9828301b6077c14e801d050a01a41e4803b18be0de41c6885281f3002c19a808281d7002c102808325aa005c01c814102620262073c6911f39028602681cc8107002c04180a101cb1bec37e8f8b05fe522a050c08300160eac050948b0f7e115422980050b4607ec65440a1874a020c0058205153e050405080e5044610fa072c6f31bbe00147398ca881434f746ef86ed0b92503422082bd1a3e31e465380a105a22ce2050cc7904662ca2041c04d040a050437e8083003e3ee2041c00b0649019e01881b9003e3c2a011c5e105f5002e12b829b062e097c9c9800b154237d46ef843f087a00142d182111951002e011825f011a002c05081b68017002c011948b04be05dc07340238016097c086802880170814011825f272600c412b85f70bfa1a3434386911f3a03ac745804d0016099418381fd24aa514c03386eb02e2020c00e89530696039466f40eb84ae0c2c12f80eb0dde03e40fe40eb98be08143488f9d0d0e1a342fe85f70046097c9c9803101ca1acc2d7824f036e342c0dc40e5a8fa213c1c4884280470394046825705360454084817704be008c07580e788ae3a4c2d585a301ce0eac63140eb822a008c084825704be4e4c046854701d60a6c11f948a8047081412b829b06160c5c12f80f90d22008a08ac10902e6095c18b825f272600c401481ab00ce111c046820504ca073418a81fd24aa10740128d8d021a051c191868d02e200545e2410d888e0c22084c25f060e06dc12f80a18756095c185829b05fa02840d886db02f9041e262820481ff0c3401c40ed82de2342062c7cb161608cc67a40c3816e2a7a055d475015609da05ec01711a6017c05b815e815f313c64040938412234c0b1817a811302dc5694087843a0c6c096812880e70b4c5734011892612542d78451002101c6a32898480c7)) (q (ReplayFast.packedGroup 6 0x2b92022c03b0106010e75c8037806e081201ec03109e2020a01dc0eb006233dc0018294806f09ac04b402f808a0c82015c5ab0005008e23d8204803301340364017803e234a008c09507ca0564a3a40098012006410a400385ca0794011800300d2000c0f28031002200ac00b886102ce2cd2015c055002e2b92008c01700220b4c0158055002e2cc2015c00300621fe40f2803110de01dc00b80571661008e172806b011a03ac00188d300ae008c00b801117fa059c1768c81063200ac82b85e1005e2cd43358b0d153e2ce40c684a307463f943ac402f989e2cd2015cc7b166a19846274023802e00440cb8113014100760628c30802f000c1028017022601b2001c011000600740898023090e01d492d4023803a044c00180110b9a00ac9048efd005e1f9c01b807b0076065c02680b900b617d487f9297007a010c56785e3056e008c2a682f880873bf490483e1007a360400f8031001609ac54f806700860a9c6ea85ee80cf00c400f800b01e605ac0e7810906cd00ee00185cd1dfa007401b81130bf601ea01bc0370006173477d8031003e002c01d40378006482477e80f30b9a3bec018801f0016010a017c01d0866000c77e920900561734035811304c200c40088e1f01a2091401b819700ce02446c58073056217ec0174073806203fc1d5815b0369019e00e811300063bf401b8011032e17ec3114037806201ac00e811304c203440018efd2412387c01b801f0016016c8ee8dd3097e1c84021cc51004a021200ec0030062004400e91ab008600c400f800b007a522c2e081671d661814033812300e603246b5802510dd019e149948a803b000c00e8043a41202ec799401d8006002c008803d00860074a4585c11d66181414982b6803b00c400e40438022000c018800b02ce522c00ec01d009a02e4785403d8062007c00581cf0077042462840038062002c01d8067009a02e403e803d0bc23bd40218ec70c0a415c00c85bd23d219244918003143d010e033803b00fa29e41488031007a3bd42f080b9003e002c08980610086023c07e86231016430c3e8408f8062019c01d807d14f20a4401e8ef50086018408985e11c42101c05c8c5100e6091431187e710160ae48618ec480fb019c01d8031003e002c035807d18a204240398245011e044c241826100860adc0a782b303460f148d64043808635c2047c0310016059c15b82b5081a363203ec06700760044102811300fa0a4c3fb407d822600c4035807d05e2363203ec00b0226059c00f80fd006202e402780c102f1019e033820480e700c400f800b03da023a033c03b0022044c04c800b022616fc30285e10eb200c4005811317fa019c29e801f153e16fc30285e1095a12bc0b38301098a01ac1d282f100e60afc07e8179009e02cc02f817b00aa15e48d380f107de28da039c01f006214f454f800b05060d9c0f6805e80cf044c0358067074a1bc40d4808d05e2044468f92a480cf044c00585bf0c0a1784149807c80770044033803b032e12bca45403b80ce00c400f800b00d6006402680b9005200ec060811304c247746198c6118a2073c07e8273101604746ea86aa80cf0044039804d0d56019c0088113090e10d4039804d0062002c11780bd18a23b3c06380d7045232cc0678b6281af00c40058b7b0532033e074886e818f00c400582370cfa08b443780e916bd02f603380110226121c21a807300b64d3c00f800b04d62a7c02681cf01fa0a7c15082a3101601ec61985eb18f208c40f9811d04560bca033c01100e602e40268067061101ce018800b032e044c05e886f00aa01ca05ec1970226522c25680bd195201dc063805515cd031e00f800b039e0a94018801f00160bd402f40bda91600c400f800b065e0a0c063808f83b621ba042c86f05c2216203dc06b0b5e188c329407580d6124c6aa827d062500461728010805f16bc86981f8802300c403a802f00224a2419c4075805e372c1358eb9195100be13592d4802302140188011022a00bc03a806b097e046c75a407580ea3ad412b806b041a1542017c4a700c63a840028eb5019e110c0d08d9a802303946e58ca9005e129c00882cb0b9a00ac90481f921a616bc2f480cf00c603949aa8f55153e01ec00f82c9030a234c02b8b31011e2b5203dca9f1eaa4d5403180e51b96073c02780fb25b2103405d80bc805f0044017807b0b9a3bec179407b81ca372c654402f81ca372c3908ca880230044256807a802303946e58011005e035a03dcdcb01ca035a017c07b01ca372c58c80631e6200bc165802b03f210a42ce8d6101b60c4416b854b26aa3d5456481e30cc6368a017c07b1e62129c03180e5085a00bc6e5806b0f4e0a0c11c825901c61e1c15b82570fae154422185312032497a071c7a703ee21bc988882080f7372c07285a30b9a17247328bb501c601ec37940e38f4e0774071814c8023372c0728eb51e8e095c56480110b4a17343d3811903ba040c07182c710dd046675a85e500c6068432840119d4200140068eb504ae110c00887d6822b17146a24109858a049a06bccd101ae33ea081c1dd0f4e2c0433e816081cb00c423b40b5816a25fa070c3db07520ffc18786df1e76079c0d7904281af2c341548cf2817f121410240b9834e00a202cc47901c100e626880811aba4652014c029040a12140268c7918be) (ReplayFast.packedGroup 6 0xc2c1d4801702ae234c23d80a6802f0024001800b0606005c73583270dda11cc16c4017801213ec18181ff00060ea4005830b003e022c825810b0dda045a001c0090536002401880270dfa008417c80030616007c00b91fd0a323ce4292948b1b56327200bc017032200c40158003003e00bc7878e97059100be018801f0056005c166802e806700c400a402fa2f600545d08b9703322f22015c0270dfa005c0c8802b0b96009c001802b0b4645a4355402b8802009c7f18aec804f008400b8027017e0642013c0090062008400b830b003e022c8fe8525020e009c23c81d2804f0024018802101160b3401582f9002e007c18591fd0a4a00442fd800304224f24017802724be01440048031059a008417c830b05ba00546cc802d157900ae00480310042022c00b801f061647f429282cd00062a7c05b8ad30042022c03c801680430084004830b058e00aa010c031052a0076004826e8007007c46980090062000c36f86fb028e149c1a8830b003e1054075801d01c201b430285db0bbe0bac6ca8157033a1c042cf809b02790076004803100061b7c37d801d030e03ac0a386f720520ffc177830b05f200cc181820d0276008421886c3202a1b8c6ce8a8b032a02bc24f403380061b7c37d847903f900861ed8d6700664d0a00ec0eb0a7a09a423c81c080070ffc010801d277a000c01b80eb006900de00480310042007400b830b003e02b49c08d9904ba45f413a811e806b48f40048021003a005c1858a9f0c6600b45c6818302c62d1a016c03100fd00860048031002e0ffc185801f05920c6415e8619084a075c10983dd01ea01fc06c401d802e00740c8801f006d0076004801f09460c2c0b481511c2d006e14d800984ae2a7c0758008802300c44384009806221c40048017003e0044029804715c9004601882050012005c00f85450a96006c037802100220074728807915ca120422e8edf01cd00760048017003e022c016401180620024102801b00de00840898257002e007c1248011031a022c0ba8f8d0a422a2c1ee8a7101b10046004806f0042005c00f8e5102ae1484008401b8062081412b8009002e007c124824d07460ea40c6805900360074686847b05aa32bc63c8ed9016e2f6460380238cca03da00ec2490012007c12b818d002e029c0ab819b0111006e1248009003e095c1d1818d040a005c00d918b0492002400f8257074606342a2854b090211ec28d86ed195d006e1248009016e005a008c2490012007c12b818d002e02dc6004009849a2aa401a8008801f234c0838bf0801300c412b82490a8a003c0258009003600ec005825f004600440c681e10092335c146906d1c760da49d8804f241211cc083801c8047008c005403b8062006c004800f04ae15142a5803b1d7239e423d845d03dd00ee00788d304ae092404e80ee8037002400788d304ae15142a585df1d164b5423a845b0a36012437880ee8013003c46982570492002401e84a30036010a004c0090076015400788d304ae01140c882c323fa116c6dc85fb0df1011612480090076015400788d304ae002c836804323fa116c6dc804480ab003c02588d304ae092406a814b0272335c01e80ef00160cdc1028479195100f60188eda80770024007804b11a6095c124803b01aa04e419d8cd701de3ae47458e7908f63a9c1bf810701862ffa01dc009001e234c12b82490076128c8368e17006e064201dc03b014e0cec077403b84ae00ea004c00f11a6095c0048157007a092402b800f0096095c25180491eaa116c2fd820508f63c74654400991a6151402d9475039200240c880a700aa002a004c031001e00fc004806480b7015c0078257288e116c2d5946280af003c12b805700b6511c22d8db9008a115202dc00f11a6095c2a294750392016c0538eb91d1639e423d87c480b7003c12b8f5500ab0b9402a4057801e234c12b8157008601246fc8f5508b601162fd86f28087095c01ec0a70077008c75c401184ae0044102400f840a095c007801180c6092412680931801003e12b82490a96128c0c6800f0022081401e906d06d600dc105803a807b00c412480eb11a6095c12685450a9600b40b48f4f0d7e3b7c37e805f08fe0802016c03104ae09242a5831d032212041964011801e095c12484a31c2e01140c688d300220644836836b0085004612b8249006d003e12b8249006e003c0228257049206342518011040a044c01692c70de60dbc37e4011801e011412f824904ae063425185450912044c724805528ea004494f8e37007a073c8368bae80ab00c412b82490999011601882570492128c1968099254a0282007c03104ae0924007832d11a6093407581bb15c9003e12482570a9601147a786e5001d01161248257031a152c4698545008a147c2a281cb0392064413c836b0075011612b824909464a7c2a5909100874a5401dcae518860864619400f8062095c124854509463d3c0de800f015500b623f8df48057097c016802b01f100de0189203037900ae0058df5281a1bf200cc03101a1002e00c800b0076028200cc0310031002e01880370016018c229802b09e100f60188108801700dc01d8043008a002c229802b00790116018803b0086029401b804500aa3ad49aa805b096e03ac076805680b71a4c01888d101da38e202bcbd10ff101560188043019a))) (q (q (ReplayFast.packedGroup 4 0x2c1d183a905f2003c00a82c9059a100c15e9187042643840c78365008202a4009818900fe2d1200ac0090536002400f830b00060ea40ab800f0746063446980a7001e007c00188d30746030c0048031002a000c1d1800b001e005c37682050902007c128830b0752055c0c688d3035a008403888708043021c5ca4017801200c400180151d3e1bb40078a9f040a002c2408485003e094417c830b192e0ea40ab83a3031a234c12f8e1b0c663bdc2e780dd1db202dc0168b491686008c5c54015801200c40078a9f040a000c005847b003e094417c830b192e0e8c0c680cb00ba00547bb802c801f0024018801f0616000c1d4801702ae002c17c800f00423ddc056802d1689008600b80138012007c00183a90616021c469400f8012007c18580030752005c4698087001200c400f8003001e0b2474b830b0752005c0ab88d315a20144008400f801200c400b81a1003e000c00582f911a6097c1d483a3070a0c2c00788711b46004c05a805105c6067c01c88f0801f002401880d10006002c12f81a101a6007c18583a9002e0be41d1800f014600845e9810d0476020459f40218062034c0ab8e5b0fe62e62007c0090062000c005825f0342034c00f830b0752005c0ab82f917a6043411d8e5b01022cfc64b800f05fa0024001800b003e) (ReplayFast.packedGroup 3 0x43c177804d03aa4a42003c2ef1802006400388d2803300b408780190052522a00cc02d05de000c1028481004a3144004c02d00020374087801d086e3cd417a82a51951001e05b802a8003006c016810f003a0004a458019016210440118445000e0022000c001003300640198bac800300b40018001003d00b600e80970409003e080800e8057003c0018a9f03420412013c1a105de0632008c7fb002100960128010804703ac88640218496004200fc0311d35005e0189380802b037c008400980620024871401380623872000c01100020184628809f0015003e0758aa6801703ac0e74003801200c400f830b0006)) (q (ReplayFast.packedGroup 2 0x149c1468df90601001600182ef004a001406e800b18a10016000802b0a4e168c74a845b007e00740028021002e004457240058056149c2d1845b007e0014006801b02fe055416040018002001c177913f0006009462840078002001c00c82ef0056149c0038013005a043ca458009002900660139373005a) (ReplayFast.packedGroup 0 0x4001800f14b9000600080050056))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27365 : (runProg 6 (evenMask 217) (s27365,get4 s27365 0) p27365).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h39 h44 h62 h80 h84 h103 h108 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4641 u39 39) u62 62) u103 103) u126 126)
  have u81 := (R (R (R (R Z4642 u39 39) u62 62) u103 103) u126 126)
  have u33 := (R (R (R (R Z4643 u39 39) u62 62) u103 103) u126 126)
  have u97 := (R (R (R (R Z4644 u39 39) u62 62) u103 103) u126 126)
  have u20 := (R (R (R (R (R Z5395 u39 39) u62 62) u84 84) u103 103) u126 126)
  have u13 := (R (R (R (R Z6321 u16 16) u44 44) u80 80) u108 108)
  have u77 := (R (R (R (R Z6322 u16 16) u44 44) u80 80) u108 108)
  have u61 := (R (R (R (R Z6323 u16 16) u44 44) u80 80) u108 108)
  have u125 := (R (R (R (R Z6324 u16 16) u44 44) u80 80) u108 108)
  have u64 := (R (R (R (R (R Z7473 u16 16) u44 44) u80 80) u108 108) u128 128)
  have good : Claims4 f s27365 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4754,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u20 Z941 20),(R (R Z5565 u39 39) u103 103),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u93 Z1581 93),(R (R (R (R Z7300 u16 16) u44 44) u80 80) u108 108),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u124 Z2668 124)⟩,⟨⟨Z262,Z4906,Z262,Z262⟩,⟨Z1143,(R (R Z5781 u62 62) u126 126),Z1143,Z1143⟩,⟨Z1857,(R (R (R (R Z7472 u16 16) u44 44) u80 80) u108 108),Z1857,Z1857⟩,Z2867⟩,⟨⟨Z391,Z5101,Z391,Z391⟩,⟨Z1251,Z6812,Z1251,Z1251⟩,⟨(R u109 Z2121 109),(R (R Z7671 u44 44) u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u64 Z3216 64)⟩,⟨⟨Z555,Z5278,Z555,Z555⟩,⟨Z1411,Z6995,Z1411,Z1411⟩,(R u109 Z2412 109),Z3579⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4799,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z996 20),(R (R Z5628 u39 39) u103 103),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1653 u80 80),(R (R Z7370 u44 44) u108 108),(R Z1653 u80 80),(R Z1653 u80 80)⟩,Z2764⟩,⟨⟨Z291,(R (R Z4958 u39 39) u103 103),Z291,Z291⟩,⟨Z1179,(R (R Z5827 u39 39) u103 103),Z1179,Z1179⟩,⟨Z1937,Z7518,Z1937,Z1937⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z455 u77 77),(R (R Z5146 u62 62) u126 126),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1323,(R (R Z6841 u44 44) u108 108),Z1323,Z1323⟩,⟨(R Z2186 u108 108),Z7719,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3326⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z5429 u62 62) u126 126),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1445,(R (R Z7061 u44 44) u108 108),Z1445,Z1445⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3647⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4826,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1042,(R (R (R (R Z5685 u39 39) u62 62) u103 103) u126 126),Z1042,Z1042⟩,⟨(R Z1761 u97 97),(R (R Z7414 u16 16) u80 80),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R Z2810 u39 39)⟩,⟨⟨Z331,(R (R Z5004 u39 39) u103 103),Z331,Z331⟩,⟨(R u20 Z1202 20),Z6726,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1975,(R (R Z7581 u44 44) u108 108),Z1975,Z1975⟩,Z2992⟩,⟨⟨Z497,(R (R Z5188 u62 62) u126 126),Z497,Z497⟩,⟨Z1352,Z6895,Z1352,Z1352⟩,⟨(R u45 Z2298 45),(R (R Z7797 u44 44) u108 108),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3437⟩,⟨⟨(R Z696 u13 13),(R (R Z5473 u39 39) u103 103),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u93 Z1485 93),(R (R Z7100 u44 44) u108 108),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2552 113),Z3764⟩⟩,⟨⟨⟨Z182,(R (R Z4860 u39 39) u103 103),Z182,Z182⟩,⟨Z1118,(R (R Z5736 u62 62) u126 126),Z1118,Z1118⟩,⟨Z1821,(R (R Z7438 u16 16) u80 80),Z1821,Z1821⟩,(R u64 Z2842 64)⟩,⟨⟨Z360,(R (R Z5056 u62 62) u126 126),Z360,Z360⟩,⟨(R u20 Z1219 20),(R (R Z6784 u16 16) u80 80),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2070,Z7637,Z2070,Z2070⟩,Z3038⟩,⟨⟨Z518,(R (R Z5245 u62 62) u126 126),Z518,Z518⟩,⟨Z1386,(R (R Z6952 u44 44) u108 108),Z1386,Z1386⟩,(R u109 Z2356 109),Z3527⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R Z5530 u62 62) u126 126),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u93 Z1531 93),(R (R Z7194 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2605 113),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4760 u39 39) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z981,(R (R Z5582 u62 62) u126 126),Z981,Z981⟩,⟨(R u93 Z1591 93),(R (R Z7304 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2708 113)⟩,⟨⟨Z276,(R (R Z4913 u39 39) u103 103),Z276,Z276⟩,⟨Z1147,(R (R Z5792 u39 39) u103 103),Z1147,Z1147⟩,⟨(R Z1866 u108 108),Z7489,(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2873⟩,⟨⟨(R Z400 u80 80),(R (R Z5113 u62 62) u126 126),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u29 Z1255 29),Z6820,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2156,Z7678,Z2156,Z2156⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z559,(R (R Z5288 u39 39) u103 103),Z559,Z559⟩,⟨(R u20 Z1415 20),Z7011,(R u20 Z1415 20),(R u20 Z1415 20)⟩,Z2435,Z3594⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4805 u39 39) u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z1000 20),Z5637,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R Z7399 u16 16) u80 80),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,Z2776⟩,⟨⟨Z295,Z4968,Z295,Z295⟩,⟨Z1184,(R (R (R (R Z5837 u39 39) u62 62) u103 103) u126 126),Z1184,Z1184⟩,⟨Z1953,(R (R Z7546 u44 44) u108 108),Z1953,Z1953⟩,(R u113 Z2934 113)⟩,⟨⟨Z471,Z5156,Z471,Z471⟩,⟨Z1330,(R (R Z6849 u44 44) u108 108),Z1330,Z1330⟩,⟨Z2209,(R (R Z7741 u44 44) u108 108),Z2209,Z2209⟩,Z3339⟩,⟨⟨Z594,(R (R Z5441 u62 62) u126 126),Z594,Z594⟩,⟨(R u124 Z1452 124),(R (R Z7071 u16 16) u80 80),(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u113 Z2511 113),Z3716⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4831,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1077 93),(R (R Z5703 u62 62) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z7423 u16 16) u80 80),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,Z2820⟩,⟨⟨Z343,Z5014,Z343,Z343⟩,⟨(R u20 Z1206 20),Z6736,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2042,Z7592,Z2042,Z2042⟩,(R Z3021 u60 60)⟩,⟨⟨Z501,Z5211,Z501,Z501⟩,⟨Z1356,Z6928,Z1356,Z1356⟩,⟨(R u109 Z2315 109),Z7804,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3455⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R (R Z5484 u39 39) u103 103),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 Z1493 93),(R (R Z7121 u44 44) u108 108),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2556 113),Z3811⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4874 u62 62) u126 126),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1124,Z5749,Z1124,Z1124⟩,⟨Z1828,(R (R Z7447 u16 16) u80 80),Z1828,Z1828⟩,Z2847⟩,⟨⟨Z369,Z5061,Z369,Z369⟩,⟨Z1230,(R (R Z6788 u16 16) u80 80),Z1230,Z1230⟩,⟨Z2074,(R (R Z7645 u44 44) u108 108),Z2074,Z2074⟩,Z3051⟩,⟨⟨Z539,Z5254,Z539,Z539⟩,⟨Z1392,Z6957,Z1392,Z1392⟩,(R u109 Z2362 109),Z3533⟩,⟨⟨Z900,Z5538,Z900,Z900⟩,⟨Z1553,Z7215,Z1553,Z1553⟩,(R u113 Z2615 113),Z3881⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z4769,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z986 u81 81) u84 84),(R (R Z5600 u39 39) u103 103),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R u93 Z1595 93),Z7320,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R Z2731 u125 125)⟩,⟨⟨Z283,Z4925,Z283,Z283⟩,⟨Z1158,(R (R Z5805 u62 62) u126 126),Z1158,Z1158⟩,⟨(R Z1870 u108 108),Z7496,(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2885⟩,⟨⟨(R Z404 u80 80),(R (R Z5125 u62 62) u126 126),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u93 Z1286 93),Z6824,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2170,(R (R Z7705 u44 44) u108 108),Z2170,Z2170⟩,(R u64 Z3273 64)⟩,⟨⟨Z563,(R (R Z5296 u62 62) u126 126),Z563,Z563⟩,⟨(R u20 Z1421 20),Z7022,(R u20 Z1421 20),(R u20 Z1421 20)⟩,(R (R Z2483 u80 80) u108 108),Z3616⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4812,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z1004 20),Z5654,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1736 u33 33),(R (R Z7403 u16 16) u80 80),(R Z1736 u33 33),(R Z1736 u33 33)⟩,Z2783⟩,⟨⟨Z299,Z4981,Z299,Z299⟩,⟨Z1194,(R (R Z5862 u62 62) u126 126),Z1194,Z1194⟩,⟨Z1966,Z7552,Z1966,Z1966⟩,(R (R Z2969 u60 60) u62 62)⟩,⟨⟨Z478,Z5164,Z478,Z478⟩,⟨Z1343,(R (R Z6863 u44 44) u108 108),Z1343,Z1343⟩,⟨Z2230,(R (R Z7750 u44 44) u108 108),Z2230,Z2230⟩,Z3393⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z5446 u39 39) u103 103),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1468 29),(R (R Z7077 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,Z2522,Z3735⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4840,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R Z1091 u81 81),(R (R Z5715 u62 62) u126 126),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1811,(R (R (R (R Z7427 u16 16) u44 44) u80 80) u108 108),Z1811,Z1811⟩,(R Z2834 u103 103)⟩,⟨⟨(R Z350 u103 103),(R (R Z5032 u39 39) u103 103),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1210,(R (R Z6749 u16 16) u80 80),Z1210,Z1210⟩,⟨Z2046,(R (R Z7612 u44 44) u108 108),Z2046,Z2046⟩,(R u124 Z3028 124)⟩,⟨⟨Z505,Z5223,Z505,Z505⟩,⟨Z1360,(R (R Z6934 u16 16) u80 80),Z1360,Z1360⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z7823 u44 44) u108 108),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3462⟩,⟨⟨Z724,Z5493,Z724,Z724⟩,⟨(R u29 Z1502 29),(R (R Z7145 u44 44) u108 108),(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2575,Z3830⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R (R Z4881 u39 39) u62 62) u103 103) u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1134,Z5760,Z1134,Z1134⟩,⟨Z1837,(R (R Z7455 u16 16) u80 80),Z1837,Z1837⟩,Z2853⟩,⟨⟨(R Z378 u16 16),(R (R Z5065 u39 39) u103 103),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1237,Z6795,Z1237,Z1237⟩,⟨(R Z2079 u103 103),Z7656,(R Z2079 u103 103),(R Z2079 u103 103)⟩,(R u124 Z3093 124)⟩,⟨⟨Z544,Z5259,Z544,Z544⟩,⟨Z1400,Z6974,Z1400,Z1400⟩,(R u45 Z2383 45),Z3542⟩,⟨⟨Z928,(R (R Z5549 u62 62) u126 126),Z928,Z928⟩,⟨(R u29 Z1557 29),(R (R Z7265 u44 44) u108 108),(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2628,Z3889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z4776 u39 39) u103 103),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z992 20),Z5610,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u64 Z1624 64),(R (R Z7336 u44 44) u108 108),(R u64 Z1624 64),(R u64 Z1624 64)⟩,Z2757⟩,⟨⟨Z287,(R (R Z4935 u62 62) u126 126),Z287,Z287⟩,⟨Z1171,(R (R (R (R Z5821 u39 39) u62 62) u103 103) u126 126),Z1171,Z1171⟩,⟨(R (R Z1920 u97 97) u103 103),Z7507,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R Z2890 u128 128)⟩,⟨⟨(R u65 Z440 65),(R (R Z5136 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1304 u81 81),Z6833,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2182,(R (R Z7713 u44 44) u108 108),Z2182,Z2182⟩,Z3319⟩,⟨⟨Z568,(R (R Z5312 u62 62) u126 126),Z568,Z568⟩,⟨(R u20 Z1430 20),Z7049,(R u20 Z1430 20),(R u20 Z1430 20)⟩,(R (R (R Z2487 u80 80) u108 108) u128 128),Z3620⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4818 u39 39) u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z1008 20),Z5666,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1755,(R (R Z7407 u16 16) u80 80),Z1755,Z1755⟩,Z2787⟩,⟨⟨Z317,Z4991,Z317,Z317⟩,⟨Z1198,(R (R Z6716 u16 16) u80 80),Z1198,Z1198⟩,⟨Z1971,(R (R Z7571 u44 44) u108 108),Z1971,Z1971⟩,(R u124 Z2976 124)⟩,⟨⟨Z491,(R (R Z5171 u39 39) u103 103),Z491,Z491⟩,⟨Z1348,(R (R Z6867 u44 44) u108 108),Z1348,Z1348⟩,⟨(R Z2237 u108 108),(R (R Z7776 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3399⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z5456 u39 39) u103 103),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1474 29),Z7084,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u49 Z2530 49),Z3760⟩⟩,⟨⟨⟨Z172,(R (R Z4851 u39 39) u103 103),Z172,Z172⟩,⟨Z1111,(R (R Z5727 u39 39) u103 103),Z1111,Z1111⟩,⟨(R Z1815 u97 97),(R (R Z7434 u16 16) u80 80),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R Z2838 u103 103)⟩,⟨⟨Z354,(R (R Z5040 u62 62) u126 126),Z354,Z354⟩,⟨(R u20 Z1214 20),(R (R Z6780 u16 16) u80 80),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2050,Z7618,Z2050,Z2050⟩,(R u124 Z3032 124)⟩,⟨⟨Z509,(R (R Z5233 u62 62) u126 126),Z509,Z509⟩,⟨Z1382,(R (R Z6940 u16 16) u80 80),Z1382,Z1382⟩,(R u45 Z2333 45),Z3493⟩,⟨⟨(R Z750 u13 13),(R (R Z5519 u62 62) u126 126),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u29 Z1508 29),(R (R Z7173 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2591 49),Z3853⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4896 u62 62) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1138,(R (R Z5767 u39 39) u103 103),Z1138,Z1138⟩,⟨Z1850,(R (R (R (R Z7468 u16 16) u44 44) u80 80) u108 108),Z1850,Z1850⟩,(R u64 Z2857 64)⟩,⟨⟨Z383,Z5090,Z383,Z383⟩,⟨Z1247,Z6806,Z1247,Z1247⟩,⟨(R u45 Z2084 45),Z7663,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨Z548,Z5271,Z548,Z548⟩,⟨Z1407,(R (R Z6985 u44 44) u108 108),Z1407,Z1407⟩,(R u45 Z2395 45),Z3574⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R (R Z5559 u39 39) u103 103),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R u29 Z1567 29),(R (R Z7294 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2660,(R (R Z4743 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4755,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z962 u17 17),(R (R Z5570 u62 62) u126 126),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u93 Z1582 93),(R (R Z7301 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u124 Z2671 124)⟩,⟨⟨Z263,Z4907,Z263,Z263⟩,⟨Z1144,(R (R Z5784 u62 62) u126 126),Z1144,Z1144⟩,⟨Z1860,(R (R Z7475 u16 16) u80 80),Z1860,Z1860⟩,Z2869⟩,⟨⟨Z392,Z5102,Z392,Z392⟩,⟨(R Z1252 u84 84),Z6813,(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨(R u109 Z2122 109),Z7673,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z3237 u61 61)⟩,⟨⟨Z556,(R (R Z5283 u62 62) u126 126),Z556,Z556⟩,⟨Z1412,(R (R Z7002 u44 44) u108 108),Z1412,Z1412⟩,(R u109 Z2420 109),Z3589⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4800,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z997 20),(R (R (R (R Z5630 u39 39) u62 62) u103 103) u126 126),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1654 u128 128),(R (R Z7380 u44 44) u108 108),(R Z1654 u128 128),(R Z1654 u128 128)⟩,Z2770⟩,⟨⟨Z292,Z4962,Z292,Z292⟩,⟨Z1180,(R (R Z5828 u39 39) u103 103),Z1180,Z1180⟩,⟨Z1940,Z7520,Z1940,Z1940⟩,(R u113 Z2921 113)⟩,⟨⟨Z459,Z5150,Z459,Z459⟩,⟨Z1327,Z6842,Z1327,Z1327⟩,⟨Z2187,Z7733,Z2187,Z2187⟩,Z3333⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z5430,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u124 Z1446 124),(R (R Z7068 u16 16) u80 80),(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u113 Z2506 113),Z3708⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4827,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1044 29),(R (R Z5686 u39 39) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1762 u97 97),(R (R (R (R Z7416 u16 16) u44 44) u80 80) u108 108),(R Z1762 u97 97),(R Z1762 u97 97)⟩,Z2815⟩,⟨⟨Z332,Z5008,Z332,Z332⟩,⟨Z1203,(R (R Z6733 u16 16) u80 80),Z1203,Z1203⟩,⟨Z1976,Z7582,Z1976,Z1976⟩,(R Z2997 u126 126)⟩,⟨⟨Z498,(R (R Z5192 u62 62) u126 126),Z498,Z498⟩,⟨Z1353,Z6901,Z1353,Z1353⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z7798 u44 44) u108 108),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3451⟩,⟨⟨Z714,(R (R Z5479 u62 62) u126 126),Z714,Z714⟩,⟨(R u93 Z1486 93),Z7101,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2553 113),Z3773⟩⟩,⟨⟨⟨Z185,(R (R Z4866 u62 62) u126 126),Z185,Z185⟩,⟨Z1119,(R (R Z5741 u62 62) u126 126),Z1119,Z1119⟩,⟨Z1822,(R (R Z7444 u16 16) u80 80),Z1822,Z1822⟩,Z2844⟩,⟨⟨Z363,Z5058,Z363,Z363⟩,⟨(R u20 Z1220 20),(R (R Z6785 u16 16) u80 80),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z2071,Z7638,Z2071,Z2071⟩,Z3041⟩,⟨⟨Z519,Z5246,Z519,Z519⟩,⟨Z1388,Z6953,Z1388,Z1388⟩,(R u109 Z2357 109),Z3528⟩,⟨⟨(R Z776 u77 77),Z5531,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 Z1532 93),(R (R (R (R Z7195 u16 16) u44 44) u80 80) u108 108),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2612 113),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4761,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z983 u81 81) u84 84),(R (R Z5586 u62 62) u126 126),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R u93 Z1592 93),Z7308,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2714 113)⟩,⟨⟨Z277,(R (R Z4919 u62 62) u126 126),Z277,Z277⟩,⟨Z1148,(R (R (R (R Z5794 u39 39) u62 62) u103 103) u126 126),Z1148,Z1148⟩,⟨Z1867,Z7490,Z1867,Z1867⟩,Z2876⟩,⟨⟨(R Z401 u80 80),Z5114,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u29 Z1260 29),Z6821,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2157 u44 44),Z7679,(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z560,(R (R (R (R Z5290 u39 39) u62 62) u103 103) u126 126),Z560,Z560⟩,⟨Z1416,(R (R Z7016 u44 44) u108 108),Z1416,Z1416⟩,(R u64 Z2449 64),Z3595⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4806,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z1001 20),(R (R Z5641 u62 62) u126 126),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z7400 u16 16) u80 80),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,Z2779⟩,⟨⟨Z296,(R (R Z4971 u39 39) u103 103),Z296,Z296⟩,⟨Z1187,(R (R Z5848 u62 62) u126 126),Z1187,Z1187⟩,⟨Z1957,(R (R Z7547 u44 44) u108 108),Z1957,Z1957⟩,(R u113 Z2939 113)⟩,⟨⟨Z472,(R (R Z5157 u39 39) u103 103),Z472,Z472⟩,⟨Z1336,Z6850,Z1336,Z1336⟩,⟨(R Z2211 u44 44),Z7742,(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3384⟩,⟨⟨Z599,Z5442,Z599,Z599⟩,⟨(R u124 Z1455 124),(R (R Z7074 u16 16) u80 80),(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u113 Z2512 113),Z3719⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4836 u62 62) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1082 93),Z5704,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1789 u33 33),(R (R Z7424 u16 16) u80 80),(R Z1789 u33 33),(R Z1789 u33 33)⟩,Z2822⟩,⟨⟨Z347,(R (R Z5019 u62 62) u126 126),Z347,Z347⟩,⟨(R u20 Z1207 20),Z6737,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2043,(R (R Z7598 u44 44) u108 108),Z2043,Z2043⟩,(R Z3022 u60 60)⟩,⟨⟨Z502,Z5213,Z502,Z502⟩,⟨Z1357,Z6930,Z1357,Z1357⟩,⟨(R u109 Z2318 109),Z7808,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3456⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R (R (R (R Z5486 u39 39) u62 62) u103 103) u126 126),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z7122,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R u113 Z2557 113),Z3813⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4875,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1128,(R (R Z5752 u62 62) u126 126),Z1128,Z1128⟩,⟨Z1830,(R (R Z7448 u16 16) u80 80),Z1830,Z1830⟩,(R u64 Z2849 64)⟩,⟨⟨Z372,Z5062,Z372,Z372⟩,⟨Z1231,(R (R Z6789 u16 16) u80 80),Z1231,Z1231⟩,⟨Z2075,Z7646,Z2075,Z2075⟩,(R u124 Z3080 124)⟩,⟨⟨Z541,(R (R Z5256 u62 62) u126 126),Z541,Z541⟩,⟨Z1394,Z6959,Z1394,Z1394⟩,(R u109 Z2364 109),Z3536⟩,⟨⟨(R Z908 u17 17),(R (R Z5540 u62 62) u126 126),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u29 Z1554 29),Z7233,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2616 113),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4770,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z988 u81 81),Z5604,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1604,Z7321,Z1604,Z1604⟩,Z2734⟩,⟨⟨Z284,Z4926,Z284,Z284⟩,⟨Z1167,(R (R Z5812 u62 62) u126 126),Z1167,Z1167⟩,⟨(R u109 Z1905 109),Z7501,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z2887 u128 128)⟩,⟨⟨(R Z405 u80 80),Z5127,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u93 Z1287 93),Z6825,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2171,Z7706,Z2171,Z2171⟩,(R u64 Z3274 64)⟩,⟨⟨Z564,(R (R Z5301 u62 62) u126 126),Z564,Z564⟩,⟨(R u20 Z1424 20),Z7027,(R u20 Z1424 20),(R u20 Z1424 20)⟩,(R (R (R Z2484 u80 80) u108 108) u128 128),Z3617⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4814,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u20 Z1005 20),(R (R Z5655 u39 39) u103 103),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1749,(R (R (R (R Z7404 u16 16) u44 44) u80 80) u108 108),Z1749,Z1749⟩,(R Z2784 u126 126)⟩,⟨⟨Z300,Z4982,Z300,Z300⟩,⟨Z1195,(R (R Z5864 u62 62) u126 126),Z1195,Z1195⟩,⟨Z1967,Z7553,Z1967,Z1967⟩,(R Z2970 u60 60)⟩,⟨⟨Z486,(R (R Z5165 u39 39) u103 103),Z486,Z486⟩,⟨Z1344,(R (R Z6864 u44 44) u108 108),Z1344,Z1344⟩,⟨Z2232,Z7754,Z2232,Z2232⟩,Z3394⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z5452 u62 62) u126 126),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1469 29),(R (R Z7078 u16 16) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u49 Z2523 49),Z3756⟩⟩,⟨⟨⟨Z159,(R (R Z4841 u39 39) u103 103),Z159,Z159⟩,⟨Z1095,(R (R Z5717 u39 39) u103 103),Z1095,Z1095⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z7428 u16 16) u80 80),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,Z2835⟩,⟨⟨(R Z351 u103 103),(R (R (R (R Z5034 u39 39) u62 62) u103 103) u126 126),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1211,(R (R Z6764 u16 16) u80 80),Z1211,Z1211⟩,⟨Z2047,(R (R Z7613 u44 44) u108 108),Z2047,Z2047⟩,(R u124 Z3029 124)⟩,⟨⟨Z506,Z5224,Z506,Z506⟩,⟨Z1362,(R (R Z6935 u16 16) u80 80),Z1362,Z1362⟩,⟨Z2329,Z7833,Z2329,Z2329⟩,Z3463⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z5497 u62 62) u126 126),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1503 29),(R (R Z7154 u44 44) u108 108),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2576 49),Z3845⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4882 u39 39) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1135,(R (R Z5761 u39 39) u103 103),Z1135,Z1135⟩,⟨Z1845,(R (R (R (R Z7461 u16 16) u44 44) u80 80) u108 108),Z1845,Z1845⟩,(R u64 Z2854 64)⟩,⟨⟨(R Z379 u16 16),Z5066,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1241,(R (R Z6799 u44 44) u108 108),Z1241,Z1241⟩,⟨(R Z2080 u103 103),(R (R Z7660 u44 44) u108 108),(R Z2080 u103 103),(R Z2080 u103 103)⟩,(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩,⟨⟨Z545,(R (R Z5260 u39 39) u103 103),Z545,Z545⟩,⟨Z1402,(R (R Z6975 u44 44) u108 108),Z1402,Z1402⟩,(R u45 Z2385 45),Z3564⟩,⟨⟨Z929,(R (R Z5551 u39 39) u103 103),Z929,Z929⟩,⟨(R u29 Z1564 29),(R (R Z7274 u44 44) u108 108),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u20 Z2647 20),Z4733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4777,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z993 20),(R (R Z5615 u62 62) u126 126),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1627 u16 16),(R (R Z7346 u44 44) u108 108),(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R Z2758 u62 62)⟩,⟨⟨Z288,Z4952,Z288,Z288⟩,⟨Z1172,(R (R Z5822 u39 39) u103 103),Z1172,Z1172⟩,⟨Z1924,(R (R Z7515 u44 44) u108 108),Z1924,Z1924⟩,(R Z2891 u128 128)⟩,⟨⟨(R u65 Z441 65),Z5137,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1307,Z6834,Z1307,Z1307⟩,⟨(R Z2183 u108 108),(R (R Z7714 u44 44) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3320⟩,⟨⟨Z573,Z5420,Z573,Z573⟩,⟨Z1440,(R (R Z7053 u16 16) u80 80),Z1440,Z1440⟩,(R u49 Z2491 49),Z3639⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4822,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z1009 20),(R (R Z5670 u62 62) u126 126),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1756,(R (R Z7411 u16 16) u80 80),Z1756,Z1756⟩,Z2796⟩,⟨⟨(R Z323 u39 39),Z4993,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1199,Z6718,Z1199,Z1199⟩,⟨Z1972,Z7572,Z1972,Z1972⟩,(R u124 Z2986 124)⟩,⟨⟨Z492,Z5174,Z492,Z492⟩,⟨Z1349,Z6869,Z1349,Z1349⟩,⟨(R Z2238 u108 108),(R (R Z7777 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3432⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z5460,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u29 Z1477 29),(R (R Z7088 u44 44) u108 108),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2549 113),Z3761⟩⟩,⟨⟨⟨Z176,Z4855,Z176,Z176⟩,⟨Z1114,(R (R Z5728 u39 39) u103 103),Z1114,Z1114⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z7435 u16 16) u80 80),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R Z2839 u103 103)⟩,⟨⟨Z356,(R (R Z5045 u62 62) u126 126),Z356,Z356⟩,⟨Z1215,(R (R Z6781 u16 16) u80 80),Z1215,Z1215⟩,⟨Z2067,Z7623,Z2067,Z2067⟩,(R u124 Z3033 124)⟩,⟨⟨Z510,Z5235,Z510,Z510⟩,⟨Z1383,(R (R Z6941 u16 16) u80 80),Z1383,Z1383⟩,(R u45 Z2334 45),Z3500⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z5521,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u93 Z1527 93),(R (R Z7181 u44 44) u108 108),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2602 113),Z3854⟩⟩,⟨⟨⟨(R Z244 u77 77),(R (R Z4899 u62 62) u126 126),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1139,Z5770,Z1139,Z1139⟩,⟨Z1851,(R (R (R (R Z7469 u16 16) u44 44) u80 80) u108 108),Z1851,Z1851⟩,(R u64 Z2858 64)⟩,⟨⟨Z385,(R (R Z5094 u39 39) u103 103),Z385,Z385⟩,⟨(R Z1248 u84 84),Z6807,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u109 Z2110 109),(R (R Z7667 u44 44) u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩,⟨⟨Z550,Z5273,Z550,Z550⟩,⟨Z1408,Z6986,Z1408,Z1408⟩,(R u45 Z2398 45),Z3575⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R (R Z5560 u39 39) u103 103),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R u29 Z1568 29),(R (R Z7295 u16 16) u80 80),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u124 Z2662 124),Z4744⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4756,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z979,Z5573,Z979,Z979⟩,⟨(R u93 Z1583 93),(R (R Z7302 u16 16) u80 80),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R Z2677 u84 84)⟩,⟨⟨Z267,Z4909,Z267,Z267⟩,⟨Z1145,(R (R Z5788 u62 62) u126 126),Z1145,Z1145⟩,⟨Z1863,(R (R Z7479 u16 16) u80 80),Z1863,Z1863⟩,Z2870⟩,⟨⟨Z395,Z5103,Z395,Z395⟩,⟨(R Z1253 u84 84),Z6818,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R Z2133 u97 97),Z7674,(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z557,(R (R Z5285 u39 39) u103 103),Z557,Z557⟩,⟨Z1413,Z7003,Z1413,Z1413⟩,(R u109 Z2421 109),Z3591⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4801,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z998 20),(R (R Z5631 u39 39) u103 103),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R (R Z1655 u80 80) u128 128),Z7383,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,Z2772⟩,⟨⟨Z293,(R (R Z4964 u62 62) u126 126),Z293,Z293⟩,⟨Z1181,(R (R (R (R Z5830 u39 39) u62 62) u103 103) u126 126),Z1181,Z1181⟩,⟨Z1943,(R (R Z7524 u44 44) u108 108),Z1943,Z1943⟩,(R u113 Z2928 113)⟩,⟨⟨Z463,Z5153,Z463,Z463⟩,⟨Z1328,Z6843,Z1328,Z1328⟩,⟨(R Z2188 u108 108),(R (R Z7734 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3335⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R Z5435 u39 39) u103 103),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u124 Z1449 124),(R (R Z7069 u16 16) u80 80),(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u113 Z2507 113),Z3710⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4829,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1070 93),(R (R Z5691 u62 62) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1763 u97 97),(R (R Z7417 u16 16) u80 80),(R Z1763 u97 97),(R Z1763 u97 97)⟩,Z2817⟩,⟨⟨Z334,(R (R Z5010 u62 62) u126 126),Z334,Z334⟩,⟨Z1204,Z6734,Z1204,Z1204⟩,⟨Z2030,Z7583,Z2030,Z2030⟩,Z2999⟩,⟨⟨Z499,Z5209,Z499,Z499⟩,⟨Z1354,(R (R Z6902 u16 16) u80 80),Z1354,Z1354⟩,⟨(R u109 Z2313 109),(R (R Z7799 u44 44) u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3452⟩,⟨⟨Z716,Z5480,Z716,Z716⟩,⟨(R u93 Z1489 93),(R (R Z7111 u44 44) u108 108),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2554 113),Z3793⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4867,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1121,(R (R Z5745 u62 62) u126 126),Z1121,Z1121⟩,⟨Z1824,(R (R Z7445 u16 16) u80 80),Z1824,Z1824⟩,(R u64 Z2845 64)⟩,⟨⟨Z365,Z5059,Z365,Z365⟩,⟨Z1221,(R (R (R (R Z6786 u16 16) u44 44) u80 80) u108 108),Z1221,Z1221⟩,⟨Z2072,Z7639,Z2072,Z2072⟩,Z3043⟩,⟨⟨Z522,Z5248,Z522,Z522⟩,⟨Z1389,Z6954,Z1389,Z1389⟩,(R u109 Z2359 109),Z3530⟩,⟨⟨Z883,(R (R Z5534 u39 39) u103 103),Z883,Z883⟩,⟨(R u93 Z1534 93),Z7203,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2613 113),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4766 u62 62) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z984 u81 81) u84 84),(R (R Z5590 u39 39) u103 103),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R u93 Z1593 93),(R (R Z7313 u44 44) u108 108),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2719 113)⟩,⟨⟨Z281,Z4922,Z281,Z281⟩,⟨Z1154,(R (R Z5795 u39 39) u103 103),Z1154,Z1154⟩,⟨(R Z1868 u108 108),(R (R Z7494 u44 44) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2878⟩,⟨⟨Z402,Z5117,Z402,Z402⟩,⟨(R u29 Z1261 29),(R (R Z6822 u44 44) u108 108),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2158 u44 44),(R (R Z7690 u44 44) u108 108),(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R Z3263 u125 125)⟩,⟨⟨Z561,(R (R Z5291 u39 39) u103 103),Z561,Z561⟩,⟨(R u20 Z1418 20),(R (R Z7017 u44 44) u108 108),(R u20 Z1418 20),(R u20 Z1418 20)⟩,(R (R Z2457 u16 16) u44 44),Z3614⟩⟩,⟨⟨⟨Z87,Z4809,Z87,Z87⟩,⟨(R u20 Z1002 20),(R (R Z5648 u62 62) u126 126),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1712,(R (R Z7401 u16 16) u80 80),Z1712,Z1712⟩,(R Z2781 u126 126)⟩,⟨⟨Z297,(R (R Z4977 u62 62) u126 126),Z297,Z297⟩,⟨Z1190,(R (R Z5852 u62 62) u126 126),Z1190,Z1190⟩,⟨Z1962,(R (R Z7548 u44 44) u108 108),Z1962,Z1962⟩,(R Z2942 u125 125)⟩,⟨⟨Z475,Z5161,Z475,Z475⟩,⟨Z1341,(R (R Z6856 u44 44) u108 108),Z1341,Z1341⟩,⟨(R Z2212 u44 44),(R (R Z7748 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3385⟩,⟨⟨Z605,Z5443,Z605,Z605⟩,⟨(R u124 Z1458 124),(R (R (R (R Z7075 u16 16) u44 44) u80 80) u108 108),(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R u113 Z2515 113),Z3721⟩⟩,⟨⟨⟨Z141,Z4837,Z141,Z141⟩,⟨(R u93 Z1083 93),(R (R Z5707 u62 62) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1799,(R (R Z7425 u16 16) u80 80),Z1799,Z1799⟩,Z2828⟩,⟨⟨(R Z348 u103 103),(R (R Z5027 u62 62) u126 126),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u20 Z1208 20),(R (R Z6741 u44 44) u108 108),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2044,(R (R Z7605 u44 44) u108 108),Z2044,Z2044⟩,(R Z3024 u60 60)⟩,⟨⟨Z503,(R (R Z5220 u62 62) u126 126),Z503,Z503⟩,⟨Z1358,(R (R Z6932 u16 16) u80 80),Z1358,Z1358⟩,⟨(R u109 Z2319 109),(R (R Z7818 u44 44) u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3458⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R (R Z5487 u39 39) u103 103),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨Z1500,(R (R Z7130 u44 44) u108 108),Z1500,Z1500⟩,(R u113 Z2558 113),Z3818⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R Z4876 u39 39) u103 103),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1132,(R (R Z5753 u39 39) u103 103),Z1132,Z1132⟩,⟨Z1831,(R (R Z7449 u16 16) u80 80),Z1831,Z1831⟩,Z2850⟩,⟨⟨(R Z374 u16 16),Z5063,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1235,Z6793,Z1235,Z1235⟩,⟨Z2076,Z7648,Z2076,Z2076⟩,(R u124 Z3082 124)⟩,⟨⟨Z542,Z5257,Z542,Z542⟩,⟨Z1395,Z6960,Z1395,Z1395⟩,(R Z2381 u126 126),Z3538⟩,⟨⟨Z926,Z5541,Z926,Z926⟩,⟨(R u29 Z1555 29),Z7234,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2617 113),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4771,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z990 20),(R (R Z5606 u62 62) u126 126),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1606,(R (R Z7325 u44 44) u108 108),Z1606,Z1606⟩,Z2750⟩,⟨⟨Z285,Z4928,Z285,Z285⟩,⟨Z1169,(R (R Z5816 u62 62) u126 126),Z1169,Z1169⟩,⟨(R u109 Z1906 109),(R (R Z7505 u44 44) u108 108),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R Z2888 u128 128)⟩,⟨⟨(R u1 Z408 1),Z5129,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1292 93),Z6831,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2179,Z7708,Z2179,Z2179⟩,(R u64 Z3284 64)⟩,⟨⟨Z565,Z5302,Z565,Z565⟩,⟨Z1425,Z7037,Z1425,Z1425⟩,(R (R Z2485 u80 80) u128 128),Z3618⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4815,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z1006 20),Z5659,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1750,(R (R Z7405 u16 16) u80 80),Z1750,Z1750⟩,(R Z2785 u126 126)⟩,⟨⟨Z308,(R (R Z4983 u39 39) u103 103),Z308,Z308⟩,⟨Z1196,(R (R Z5868 u62 62) u126 126),Z1196,Z1196⟩,⟨Z1968,Z7567,Z1968,Z1968⟩,(R (R Z2972 u60 60) u62 62)⟩,⟨⟨Z488,(R (R Z5168 u39 39) u103 103),Z488,Z488⟩,⟨Z1345,(R (R Z6865 u44 44) u108 108),Z1345,Z1345⟩,⟨Z2235,(R (R Z7769 u44 44) u108 108),Z2235,Z2235⟩,Z3395⟩,⟨⟨(R Z615 u108 108),Z5453,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u29 Z1470 29),Z7082,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u49 Z2525 49),Z3758⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4847 u62 62) u126 126),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1107,(R (R Z5723 u62 62) u126 126),Z1107,Z1107⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z7429 u16 16) u80 80),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R Z2836 u103 103)⟩,⟨⟨(R Z352 u103 103),(R (R Z5035 u39 39) u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u20 Z1212 20),(R (R Z6772 u44 44) u108 108),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2048,(R (R Z7614 u44 44) u108 108),Z2048,Z2048⟩,(R u124 Z3030 124)⟩,⟨⟨Z507,(R (R Z5227 u39 39) u103 103),Z507,Z507⟩,⟨Z1380,(R (R Z6938 u16 16) u80 80),Z1380,Z1380⟩,(R u45 Z2330 45),Z3464⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z5504 u62 62) u126 126),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1505 29),(R (R Z7156 u44 44) u108 108),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2578 49),Z3847⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4887 u62 62) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1136,(R (R Z5764 u39 39) u103 103),Z1136,Z1136⟩,⟨Z1847,(R (R Z7464 u16 16) u80 80),Z1847,Z1847⟩,(R u64 Z2855 64)⟩,⟨⟨Z380,(R (R Z5071 u62 62) u126 126),Z380,Z380⟩,⟨Z1242,Z6800,Z1242,Z1242⟩,⟨(R Z2081 u103 103),Z7661,(R Z2081 u103 103),(R Z2081 u103 103)⟩,(R (R u124 Z3100 124) u128 128)⟩,⟨⟨Z546,Z5264,Z546,Z546⟩,⟨Z1403,Z6976,Z1403,Z1403⟩,(R u45 Z2386 45),Z3566⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R (R Z5557 u62 62) u126 126),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R u29 Z1565 29),Z7278,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R Z2649 u60 60),Z4737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z4782 u62 62) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z994 20),(R (R Z5623 u62 62) u126 126),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1637,Z7349,Z1637,Z1637⟩,(R Z2760 u62 62)⟩,⟨⟨Z289,Z4954,Z289,Z289⟩,⟨Z1173,(R (R Z5824 u39 39) u103 103),Z1173,Z1173⟩,⟨Z1931,Z7516,Z1931,Z1931⟩,(R Z2892 u128 128)⟩,⟨⟨(R u65 Z446 65),(R (R Z5140 u39 39) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1321,Z6839,Z1321,Z1321⟩,⟨(R Z2184 u108 108),(R (R Z7716 u44 44) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3321⟩,⟨⟨Z579,(R (R Z5423 u39 39) u103 103),Z579,Z579⟩,⟨Z1442,Z7055,Z1442,Z1442⟩,(R u49 Z2492 49),Z3642⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4824 u62 62) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z1010 20),(R (R Z5678 u62 62) u126 126),(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨(R Z1759 u97 97),(R (R Z7412 u16 16) u80 80),(R Z1759 u97 97),(R Z1759 u97 97)⟩,Z2802⟩,⟨⟨Z328,(R (R Z4994 u39 39) u103 103),Z328,Z328⟩,⟨Z1200,(R (R Z6724 u44 44) u108 108),Z1200,Z1200⟩,⟨Z1973,Z7573,Z1973,Z1973⟩,(R u124 Z2987 124)⟩,⟨⟨Z495,(R (R Z5176 u62 62) u126 126),Z495,Z495⟩,⟨Z1350,(R (R Z6886 u16 16) u80 80),Z1350,Z1350⟩,⟨(R Z2239 u108 108),(R (R Z7778 u44 44) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3433⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R (R Z5462 u62 62) u126 126),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z7095,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u113 Z2550 113),Z3762⟩⟩,⟨⟨⟨Z178,(R (R Z4857 u62 62) u126 126),Z178,Z178⟩,⟨Z1116,(R (R (R (R Z5730 u39 39) u62 62) u103 103) u126 126),Z1116,Z1116⟩,⟨Z1818,(R (R Z7436 u16 16) u80 80),Z1818,Z1818⟩,Z2840⟩,⟨⟨Z357,(R (R Z5052 u62 62) u126 126),Z357,Z357⟩,⟨Z1217,(R (R Z6782 u16 16) u80 80),Z1217,Z1217⟩,⟨Z2068,Z7635,Z2068,Z2068⟩,(R u124 Z3034 124)⟩,⟨⟨Z511,Z5236,Z511,Z511⟩,⟨Z1384,(R (R Z6942 u16 16) u80 80),Z1384,Z1384⟩,(R u45 Z2336 45),Z3509⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z5524 u39 39) u103 103),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u93 Z1528 93),(R (R Z7190 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2603 113),Z3855⟩⟩,⟨⟨⟨Z247,(R (R Z4903 u62 62) u126 126),Z247,Z247⟩,⟨Z1140,(R (R Z5772 u62 62) u126 126),Z1140,Z1140⟩,⟨Z1854,(R (R (R (R Z7470 u16 16) u44 44) u80 80) u108 108),Z1854,Z1854⟩,Z2859⟩,⟨⟨Z386,Z5098,Z386,Z386⟩,⟨(R Z1249 u84 84),Z6810,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u109 Z2115 109),(R (R Z7668 u44 44) u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩,⟨⟨Z551,(R (R Z5275 u62 62) u126 126),Z551,Z551⟩,⟨Z1409,Z6987,Z1409,Z1409⟩,(R u109 Z2409 109),Z3577⟩,⟨⟨(R Z934 u81 81),(R (R Z5562 u39 39) u103 103),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u29 Z1569 29),(R (R Z7296 u16 16) u80 80),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u124 Z2665 124),(R (R Z4749 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4757,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z980,(R (R Z5575 u62 62) u126 126),Z980,Z980⟩,⟨(R u93 Z1590 93),(R (R Z7303 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2682 49)⟩,⟨⟨Z275,Z4911,Z275,Z275⟩,⟨Z1146,(R (R Z5789 u39 39) u103 103),Z1146,Z1146⟩,⟨(R Z1865 u108 108),(R (R Z7481 u16 16) u80 80),(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2872⟩,⟨⟨Z398,(R (R Z5107 u39 39) u103 103),Z398,Z398⟩,⟨Z1254,Z6819,Z1254,Z1254⟩,⟨Z2136,Z7676,Z2136,Z2136⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z558,(R (R Z5286 u39 39) u103 103),Z558,Z558⟩,⟨Z1414,(R (R Z7009 u44 44) u108 108),Z1414,Z1414⟩,(R u109 Z2424 109),Z3593⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4802,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z999 20),(R (R Z5636 u62 62) u126 126),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z7398 u16 16) u80 80),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,Z2773⟩,⟨⟨Z294,Z4967,Z294,Z294⟩,⟨Z1183,(R (R (R (R Z5833 u39 39) u62 62) u103 103) u126 126),Z1183,Z1183⟩,⟨Z1951,(R (R Z7532 u44 44) u108 108),Z1951,Z1951⟩,(R u113 Z2933 113)⟩,⟨⟨Z466,(R (R Z5155 u62 62) u126 126),Z466,Z466⟩,⟨Z1329,Z6848,Z1329,Z1329⟩,⟨Z2189,Z7735,Z2189,Z2189⟩,Z3337⟩,⟨⟨Z593,Z5439,Z593,Z593⟩,⟨Z1451,(R (R Z7070 u16 16) u80 80),Z1451,Z1451⟩,(R u113 Z2508 113),Z3715⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4830 u39 39) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1076 93),(R (R Z5696 u62 62) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1765,(R (R Z7419 u16 16) u80 80),Z1765,Z1765⟩,Z2818⟩,⟨⟨Z340,Z5011,Z340,Z340⟩,⟨Z1205,Z6735,Z1205,Z1205⟩,⟨Z2041,(R (R Z7590 u44 44) u108 108),Z2041,Z2041⟩,Z3018⟩,⟨⟨Z500,Z5210,Z500,Z500⟩,⟨Z1355,(R (R Z6925 u44 44) u108 108),Z1355,Z1355⟩,⟨(R u109 Z2314 109),Z7803,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3454⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R (R Z5481 u39 39) u103 103),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 Z1490 93),Z7112,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2555 113),Z3810⟩⟩,⟨⟨⟨Z189,(R (R Z4868 u39 39) u103 103),Z189,Z189⟩,⟨Z1122,(R (R Z5748 u62 62) u126 126),Z1122,Z1122⟩,⟨Z1825,(R (R (R (R Z7446 u16 16) u44 44) u80 80) u108 108),Z1825,Z1825⟩,Z2846⟩,⟨⟨Z366,Z5060,Z366,Z366⟩,⟨Z1229,(R (R Z6787 u16 16) u80 80),Z1229,Z1229⟩,⟨Z2073,Z7643,Z2073,Z2073⟩,Z3044⟩,⟨⟨Z531,(R (R Z5250 u39 39) u103 103),Z531,Z531⟩,⟨Z1391,Z6955,Z1391,Z1391⟩,(R u109 Z2360 109),Z3531⟩,⟨⟨(R u20 Z894 20),Z5537,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1552 u126 126),Z7204,(R Z1552 u126 126),(R Z1552 u126 126)⟩,(R u113 Z2614 113),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4767,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z985 u81 81) u84 84),(R (R Z5596 u62 62) u126 126),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R u93 Z1594 93),Z7315,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2720 113)⟩,⟨⟨Z282,Z4923,Z282,Z282⟩,⟨Z1155,(R (R Z5800 u62 62) u126 126),Z1155,Z1155⟩,⟨(R Z1869 u108 108),Z7495,(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2879⟩,⟨⟨(R Z403 u80 80),(R (R Z5119 u39 39) u103 103),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u93 Z1281 93),Z6823,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2159 u44 44),(R (R Z7698 u44 44) u108 108),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u64 Z3272 64)⟩,⟨⟨Z562,Z5294,Z562,Z562⟩,⟨Z1419,(R (R Z7020 u44 44) u108 108),Z1419,Z1419⟩,(R (R Z2482 u108 108) u128 128),Z3615⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4811 u62 62) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u20 Z1003 20),(R (R Z5652 u62 62) u126 126),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1723,(R (R Z7402 u16 16) u80 80),Z1723,Z1723⟩,(R Z2782 u126 126)⟩,⟨⟨Z298,Z4978,Z298,Z298⟩,⟨Z1193,(R (R Z5858 u62 62) u126 126),Z1193,Z1193⟩,⟨Z1963,(R (R Z7550 u44 44) u108 108),Z1963,Z1963⟩,Z2946⟩,⟨⟨Z477,(R (R Z5163 u62 62) u126 126),Z477,Z477⟩,⟨Z1342,Z6857,Z1342,Z1342⟩,⟨Z2229,(R (R Z7749 u44 44) u108 108),Z2229,Z2229⟩,Z3392⟩,⟨⟨(R Z612 u80 80),Z5445,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1460 u84 84),(R (R Z7076 u16 16) u80 80),(R Z1460 u84 84),(R Z1460 u84 84)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3724⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4838,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R u93 Z1088 93),(R (R Z5709 u39 39) u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1800,(R (R Z7426 u16 16) u80 80),Z1800,Z1800⟩,Z2831⟩,⟨⟨(R Z349 u103 103),(R (R Z5029 u39 39) u103 103),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1209,Z6742,Z1209,Z1209⟩,⟨Z2045,Z7606,Z2045,Z2045⟩,(R u124 Z3026 124)⟩,⟨⟨Z504,Z5221,Z504,Z504⟩,⟨Z1359,(R (R Z6933 u16 16) u80 80),Z1359,Z1359⟩,⟨(R u109 Z2322 109),(R (R Z7819 u44 44) u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3460⟩,⟨⟨(R Z722 u77 77),(R (R Z5492 u62 62) u126 126),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u29 Z1501 29),(R (R Z7138 u44 44) u108 108),(R u29 Z1501 29),(R u29 Z1501 29)⟩,Z2574,Z3823⟩⟩,⟨⟨⟨(R Z193 u84 84),(R (R Z4879 u39 39) u103 103),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1133,(R (R Z5759 u62 62) u126 126),Z1133,Z1133⟩,⟨Z1834,(R (R (R (R Z7454 u16 16) u44 44) u80 80) u108 108),Z1834,Z1834⟩,(R u64 Z2851 64)⟩,⟨⟨(R Z377 u16 16),Z5064,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1236,Z6794,Z1236,Z1236⟩,⟨(R Z2078 u103 103),(R (R Z7653 u44 44) u108 108),(R Z2078 u103 103),(R Z2078 u103 103)⟩,(R u124 Z3087 124)⟩,⟨⟨Z543,Z5258,Z543,Z543⟩,⟨Z1396,Z6965,Z1396,Z1396⟩,Z2382,Z3540⟩,⟨⟨Z927,(R (R Z5543 u39 39) u103 103),Z927,Z927⟩,⟨(R u29 Z1556 29),(R (R Z7241 u44 44) u108 108),(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2626,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4773,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z991 20),(R (R Z5609 u39 39) u103 103),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u64 Z1619 64),Z7335,(R u64 Z1619 64),(R u64 Z1619 64)⟩,Z2753⟩,⟨⟨Z286,(R (R Z4929 u39 39) u103 103),Z286,Z286⟩,⟨Z1170,(R (R Z5819 u39 39) u103 103),Z1170,Z1170⟩,⟨(R u109 Z1917 109),Z7506,(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2889⟩,⟨⟨(R u65 Z434 65),(R (R Z5130 u39 39) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1293 93),(R (R Z6832 u44 44) u108 108),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2180,(R (R Z7712 u44 44) u108 108),Z2180,Z2180⟩,(R u64 (R (R Z3287 u60 60) u62 62) 64)⟩,⟨⟨Z567,(R (R Z5308 u62 62) u126 126),Z567,Z567⟩,⟨(R u20 Z1427 20),(R (R Z7046 u44 44) u108 108),(R u20 Z1427 20),(R u20 Z1427 20)⟩,(R (R (R Z2486 u80 80) u108 108) u128 128),Z3619⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4817,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 Z1007 20),(R (R Z5661 u62 62) u126 126),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1752,(R (R Z7406 u16 16) u80 80),Z1752,Z1752⟩,(R Z2786 u126 126)⟩,⟨⟨Z314,(R (R Z4989 u62 62) u126 126),Z314,Z314⟩,⟨Z1197,(R (R Z5871 u62 62) u126 126),Z1197,Z1197⟩,⟨Z1969,Z7568,Z1969,Z1969⟩,(R u124 Z2975 124)⟩,⟨⟨Z489,(R (R (R (R Z5170 u39 39) u62 62) u103 103) u126 126),Z489,Z489⟩,⟨Z1347,(R (R Z6866 u44 44) u108 108),Z1347,Z1347⟩,⟨(R Z2236 u108 108),Z7770,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3397⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5455,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1473 29),Z7083,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2528 49),Z3759⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4848,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1108,(R (R Z5725 u39 39) u103 103),Z1108,Z1108⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z7430 u16 16) u80 80),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R Z2837 u103 103)⟩,⟨⟨Z353,Z5038,Z353,Z353⟩,⟨(R u20 Z1213 20),(R (R Z6779 u16 16) u80 80),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2049,(R (R Z7615 u44 44) u108 108),Z2049,Z2049⟩,(R u124 Z3031 124)⟩,⟨⟨Z508,Z5231,Z508,Z508⟩,⟨Z1381,(R (R (R (R Z6939 u16 16) u44 44) u80 80) u108 108),Z1381,Z1381⟩,(R u45 Z2331 45),Z3465⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z5508 u62 62) u126 126),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1506 29),Z7158,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2589 49),Z3848⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4888,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1137,(R (R (R (R Z5766 u39 39) u62 62) u103 103) u126 126),Z1137,Z1137⟩,⟨Z1848,(R (R Z7465 u16 16) u80 80),Z1848,Z1848⟩,Z2856⟩,⟨⟨Z382,Z5088,Z382,Z382⟩,⟨Z1243,Z6801,Z1243,Z1243⟩,⟨Z2083,Z7662,Z2083,Z2083⟩,(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩,⟨⟨Z547,(R (R Z5266 u62 62) u126 126),Z547,Z547⟩,⟨Z1406,Z6977,Z1406,Z1406⟩,(R u45 Z2394 45),Z3572⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z5558,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R u29 Z1566 29),Z7283,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u124 Z2659 124),Z4738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4783,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z995 20),(R (R Z5625 u39 39) u103 103),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1643,(R (R Z7355 u44 44) u108 108),Z1643,Z1643⟩,Z2763⟩,⟨⟨Z290,Z4955,Z290,Z290⟩,⟨Z1175,(R (R (R (R Z5826 u39 39) u62 62) u103 103) u126 126),Z1175,Z1175⟩,⟨Z1936,Z7517,Z1936,Z1936⟩,Z2893⟩,⟨⟨(R u65 Z447 65),Z5144,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1322,Z6840,Z1322,Z1322⟩,⟨(R Z2185 u108 108),Z7718,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3325⟩,⟨⟨(R Z586 u16 16),Z5427,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u124 Z1443 124),Z7057,(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u49 Z2496 49),Z3644⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4825,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z1015 20),(R (R Z5683 u39 39) u103 103),(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨(R Z1760 u97 97),(R (R Z7413 u16 16) u80 80),(R Z1760 u97 97),(R Z1760 u97 97)⟩,Z2805⟩,⟨⟨Z329,(R (R Z5000 u62 62) u126 126),Z329,Z329⟩,⟨Z1201,Z6725,Z1201,Z1201⟩,⟨Z1974,Z7580,Z1974,Z1974⟩,(R u124 Z2988 124)⟩,⟨⟨Z496,(R (R Z5181 u62 62) u126 126),Z496,Z496⟩,⟨Z1351,(R (R Z6894 u44 44) u108 108),Z1351,Z1351⟩,⟨(R Z2240 u108 108),Z7782,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3434⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R (R Z5471 u62 62) u126 126),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u93 Z1484 93),Z7096,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2551 113),Z3763⟩⟩,⟨⟨⟨Z180,Z4858,Z180,Z180⟩,⟨Z1117,(R (R Z5731 u39 39) u103 103),Z1117,Z1117⟩,⟨Z1819,(R (R (R (R Z7437 u16 16) u44 44) u80 80) u108 108),Z1819,Z1819⟩,Z2841⟩,⟨⟨Z359,Z5053,Z359,Z359⟩,⟨(R u20 Z1218 20),(R (R Z6783 u16 16) u80 80),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2069,(R (R Z7636 u44 44) u108 108),Z2069,Z2069⟩,(R u124 Z3035 124)⟩,⟨⟨Z512,(R (R Z5239 u39 39) u103 103),Z512,Z512⟩,⟨Z1385,Z6948,Z1385,Z1385⟩,(R u45 Z2338 45),Z3510⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z5528,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u93 Z1529 93),(R (R Z7191 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2604 113),Z3861⟩⟩,⟨⟨⟨Z261,Z4904,Z261,Z261⟩,⟨Z1142,(R (R Z5777 u62 62) u126 126),Z1142,Z1142⟩,⟨Z1856,(R (R (R (R Z7471 u16 16) u44 44) u80 80) u108 108),Z1856,Z1856⟩,(R u64 Z2860 64)⟩,⟨⟨Z389,(R (R Z5100 u62 62) u126 126),Z389,Z389⟩,⟨(R Z1250 u84 84),(R (R Z6811 u44 44) u108 108),(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨(R u109 Z2116 109),(R (R Z7669 u44 44) u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3211⟩,⟨⟨Z554,(R (R Z5277 u39 39) u103 103),Z554,Z554⟩,⟨Z1410,(R (R Z6994 u44 44) u108 108),Z1410,Z1410⟩,(R u109 Z2411 109),Z3578⟩,⟨⟨Z936,(R (R (R (R Z5564 u39 39) u62 62) u103 103) u126 126),Z936,Z936⟩,⟨(R u93 Z1580 93),(R (R Z7299 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2666,Z4753⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27365 ok27365)
