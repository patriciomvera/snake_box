import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s35226 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14093884496544902529118) (lf 57349) (lf 57349)) (node (lf 10773348927599370608644) (lf 131953073193006) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 11953940561512800755716) (lf 16845668388) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1663131) (lf 7674737329858134196246) (lf 1663131) (lf 1663131))) (node (node (lf 9740205152083120300038) (lf 3457325) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 15772000427) (lf 7822338307344378200092) (lf 15772000427) (lf 15772000427)) (node (lf 128106595131529) (lf 1130517868833275972) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315693637) (lf 135255768875116) (lf 7315693637) (lf 7315693637))) (node (node (lf 87420906365067) (lf 3342691) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702859460773) (lf 7896026214343152943150) (lf 134702859460773) (lf 134702859460773)) (node (lf 7583965257) (lf 8559928836122088685576) (lf 7583965257) (lf 7583965257)) (lf 16040943787)) (node (node (lf 10256632915856606773254) (lf 9371729694952907980816) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 94905178124558540946620442) (lf 882790748511567884) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 65426781003847) (lf 8560262104693537964044) (lf 65426781003847) (lf 65426781003847)) (lf 16443662515))) (node (node (node (lf 4630585349) (lf 139654084690112) (lf 4630585349) (lf 4630585349)) (node (lf 10847144912193109426215) (lf 131953610063926) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 1630279) (lf 936839992360697894) (lf 1630279) (lf 1630279)) (node (lf 1826911) (lf 130852890460196) (lf 1826911) (lf 1826911))) (node (node (lf 1006739467) (lf 3375425) (lf 1006739467) (lf 1006739467)) (node (lf 1062944631225090188) (lf 7896026205547059920926) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15772246155) (lf 1130531063107223622) (lf 15772246155) (lf 15772246155)) (node (lf 1892455) (lf 8560226106682844512324) (lf 1892455) (lf 1892455))) (node (node (lf 44531361898505) (lf 3195253) (lf 44531361898505) (lf 44531361898505)) (node (lf 93696104703966975552176150) (lf 8855401035659521736776) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 114912724066449) (lf 118756383326216) (lf 114912724066449) (lf 114912724066449)) (lf 1067481769849749676)) (node (node (lf 237595) (lf 94568469331996) (lf 237595) (lf 237595)) (node (lf 9224227824150015983770) (lf 1130511268139532302) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 135804116164759) (lf 107761669537806) (lf 135804116164759) (lf 135804116164759)) (lf 69826975260759))) (node (node (node (lf 13221798021) (lf 3293449) (lf 13221798021) (lf 13221798021)) (node (lf 1035927981531652230) (lf 1638472) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 40136939708425) (lf 13288128539) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114587295) (lf 8560262118987189125158) (lf 17114587295) (lf 17114587295))) (node (node (lf 81000834017446539126980612) (lf 3342663) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1071961176664260750) (lf 9371720700947792756776) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 112713566560397) (lf 1130538760359821392) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911015) (lf 8707908152260916215888) (lf 16040911015) (lf 16040911015))) (node (node (lf 10134659219) (lf 3441023) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 1130480481410842632) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14295916691) (lf 8707800026287440527368) (lf 14295916691) (lf 14295916691)) (lf 140203773452463)) (node (node (lf 8117414155484147122316) (lf 112160789856286) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592303) (lf 882790749048438804) (lf 4362592303) (lf 4362592303)) (node (lf 1549287205854937160) (lf 9076734911060837531662) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 140204310421687))) (node (node (node (lf 13355786375) (lf 3473693) (lf 13355786375) (lf 13355786375)) (node (lf 128105521160359) (lf 1835104) (lf 128105521160359) (lf 128105521160359)) (node (lf 57730333745161) (lf 16846340214) (lf 57730333745161) (lf 57730333745161)) (node (lf 942181) (lf 127556637229126) (lf 942181) (lf 942181))) (node (node (lf 112711552966797) (lf 3293529) (lf 112711552966797) (lf 112711552966797)) (node (lf 64325255864341) (lf 8855337967672552390696) (lf 64325255864341) (lf 64325255864341)) (node (lf 7449747527) (lf 1130537662861443182) (lf 7449747527) (lf 7449747527)) (lf 128108608430249)) (node (node (lf 117110136283283) (lf 123154966773776) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416639157) (lf 1130531058946473992) (lf 12416639157) (lf 12416639157)) (node (lf 119311307415701) (lf 108861046964236) (lf 119311307415701) (lf 119311307415701)) (lf 132507192107241)) (node (node (lf 12953313425) (lf 123156577386536) (lf 12953313425) (lf 12953313425)) (node (lf 17114325151) (lf 1130511268676403222) (lf 17114325151) (lf 17114325151)) (node (lf 761883) (lf 8781587009179482718228) (lf 761883) (lf 761883)) (lf 2007257)))) (node (node (node (node (lf 1161938600137375748) (lf 17114783983) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 99517145063557) (lf 105565196386356) (lf 99517145063557) (lf 99517145063557)) (node (lf 125907840344261) (lf 891802896575283236) (lf 125907840344261) (lf 125907840344261)) (node (lf 6510321741) (lf 9076734915458884042774) (lf 6510321741) (lf 6510321741))) (node (node (lf 110512261111943) (lf 3391797) (lf 110512261111943) (lf 110512261111943)) (node (lf 1053937981860438154) (lf 131951865233436) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 128107668906121) (lf 1130531062973005892) (lf 128107668906121) (lf 128107668906121)) (node (lf 6778560549) (lf 7674737348549831868472) (lf 6778560549) (lf 6778560549))) (node (node (lf 96217938927759) (lf 3260777) (lf 96217938927759) (lf 96217938927759)) (node (lf 9002857885867424759972) (lf 9371846805035894243374) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7583965201) (lf 8781316786604770230280) (lf 7583965201) (lf 7583965201)) (lf 110016382146554406048989228)) (node (node (lf 118209782145171) (lf 100065222246416) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548443) (lf 972862741059141644) (lf 1548443) (lf 1548443)) (node (lf 65426780905495) (lf 7674512145478718750734) (lf 65426780905495) (lf 65426780905495)) (lf 9224480056519836713138))) (node (node (node (lf 2483200005) (lf 3219847) (lf 2483200005) (lf 2483200005)) (node (lf 100617059377319) (lf 112163071557696) (lf 100617059377319) (lf 100617059377319)) (node (lf 118210990497927) (lf 1044926383417786406) (lf 118210990497927) (lf 118210990497927)) (node (lf 6510338079) (lf 101166210285606) (lf 6510338079) (lf 6510338079))) (node (node (lf 13624254603) (lf 3522881) (lf 13624254603) (lf 13624254603)) (node (lf 1433647) (lf 112160789856286) (lf 1433647) (lf 1433647)) (node (lf 42336231399437) (lf 1130538759688732742) (lf 42336231399437) (lf 42336231399437)) (node (lf 7047274535) (lf 8560226107782356140102) (lf 7047274535) (lf 7047274535))) (node (node (lf 79724190736521) (lf 3162487) (lf 79724190736521) (lf 79724190736521)) (node (lf 105015777091751) (lf 8855392030659290234956) (lf 105015777091751) (lf 105015777091751)) (node (lf 132505178546321) (lf 134149546344456) (lf 132505178546321) (lf 132505178546321)) (lf 69826572574823)) (node (node (lf 1269907) (lf 112160655638556) (lf 1269907) (lf 1269907)) (node (lf 4362575901) (lf 972862741193359374) (lf 4362575901) (lf 4362575901)) (node (lf 9076798002144061571270) (lf 127552879132686) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 13798700558169410289718))) (node (node (node (lf 1543577607) (lf 3244301) (lf 1543577607) (lf 1543577607)) (node (lf 57727112241189) (lf 131955086458956) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745223) (lf 16846028880) (lf 57730333745223) (lf 57730333745223)) (node (lf 12986944728738600517712) (lf 118759604551736) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 95118293049483) (lf 3359055) (lf 95118293049483) (lf 95118293049483)) (node (lf 3691421747) (lf 6715425583125804515368) (lf 3691421747) (lf 3691421747)) (node (lf 114912724033677) (lf 1071975468972752984) (lf 114912724033677) (lf 114912724033677)) (node (lf 9076870068535266164902) (lf 8707908156658962727000) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14161207443) (lf 85771570872336) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 1130493675550572552) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1089988771796639890) (lf 8560262102494514708488) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 1144046262788374702)) (node (node (lf 10551960965571011592206) (lf 131951999451166) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8523341879) (lf 1130522263658627092) (lf 8523341879) (lf 8523341879)) (node (lf 119311441764553) (lf 9002983963562884136974) (lf 119311441764553) (lf 119311441764553)) (lf 9372058511608756486326))) (node (node (node (lf 11208417415) (lf 3178789) (lf 11208417415) (lf 11208417415)) (node (lf 128104447385737) (lf 6715326497336932417564) (lf 128104447385737) (lf 128104447385737)) (node (lf 110514274869385) (lf 936849887965347896) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925349) (lf 129756331606096) (lf 1925349) (lf 1925349))) (node (node (lf 7527046286980976582794) (lf 3440987) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 93091568025196665124454420) (lf 116559507521576) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5033746447) (lf 6051162634893771505672) (lf 5033746447) (lf 5033746447)) (lf 15638241481)) (node (node (lf 117110136283269) (lf 85771570872336) (lf 117110136283269) (lf 117110136283269)) (node (lf 106115288703145) (lf 1130538755527983112) (lf 106115288703145) (lf 106115288703145)) (node (lf 134704470204565) (lf 130851279847436) (lf 134704470204565) (lf 134704470204565)) (lf 132507192074449)) (node (node (lf 15100780689) (lf 100067101294636) (lf 15100780689) (lf 15100780689)) (node (lf 1441187619047702584) (lf 1130517865746268182) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1810643) (lf 9076536757075279380502) (lf 1810643) (lf 1810643)) (lf 16443449529)))) (node (node (node (node (lf 1138823) (lf 2089153) (lf 1138823) (lf 1138823)) (node (lf 125905692565637) (lf 131953475846196) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377247941) (lf 1130538757407031332) (lf 125908377247941) (lf 125908377247941)) (node (lf 6241755165) (lf 9002758795676143108132) (lf 6241755165) (lf 6241755165))) (node (node (lf 110512261177481) (lf 3211577) (lf 110512261177481) (lf 110512261177481)) (node (lf 95119232770189) (lf 6715371534432717832222) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560262138234951729288) (lf 1130537660042870852) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241445) (lf 8781587028970692018232) (lf 15638241445) (lf 15638241445))) (node (node (lf 711647915559436422) (lf 3244397) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 9002857885867424645268) (lf 109963377180726) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 62127843418129) (lf 7969732104954111623176) (lf 62127843418129) (lf 62127843418129)) (lf 132507057823949)) (node (node (lf 118209782145159) (lf 109960827043856) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564827) (lf 1130533258238197772) (lf 1564827) (lf 1564827)) (node (lf 119311441748119) (lf 6125057700878335901710) (lf 119311441748119) (lf 119311441748119)) (lf 16443662517))) (node (node (node (lf 10000343173) (lf 3326211) (lf 10000343173) (lf 10000343173)) (node (lf 127004935774343) (lf 131954281152576) (lf 127004935774343) (lf 127004935774343)) (node (lf 117661167575174) (lf 1130534359494672422) (lf 117661167575174) (lf 117661167575174)) (node (lf 1040479) (lf 118758396592166) (lf 1040479) (lf 1040479))) (node (node (lf 7453250302387237781643) (lf 3227973) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384971431) (lf 6641602578033813061672) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928820162573) (lf 1044949473161969744) (lf 59928820162573) (lf 59928820162573)) (node (lf 7986798631) (lf 8560262136579375169606) (lf 7986798631) (lf 7986798631))) (node (node (lf 14026940559) (lf 3342711) (lf 14026940559) (lf 14026940559)) (node (lf 135802102669463) (lf 117661971955796) (lf 135802102669463) (lf 135802102669463)) (node (lf 1080987069898653840) (lf 7674728314962298044424) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 8523735147)) (node (node (lf 10478164998020038606860) (lf 139648446742556) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953559213) (lf 1130485979774369812) (lf 12953559213) (lf 12953559213)) (node (lf 9076798002144061472918) (lf 7674674275065304383502) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16577880247))) (node (node (node (lf 2617368583) (lf 3457297) (lf 2617368583) (lf 2617368583)) (node (lf 31338833158153) (lf 131955623329876) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874309) (lf 16846225512) (lf 57729796874309) (lf 57729796874309)) (node (lf 1585320401323098192) (lf 134152767569976) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 95117487743109) (lf 3244369) (lf 95117487743109) (lf 95117487743109)) (node (lf 12282388627) (lf 98967321215016) (lf 12282388627) (lf 12282388627)) (node (lf 121509793800333) (lf 1130538760896692312) (lf 121509793800333) (lf 121509793800333)) (lf 108807456308923179341512744)) (node (node (lf 29139004465171) (lf 95667175669776) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339772813353) (lf 1130504670667014152) (lf 31339772813353) (lf 31339772813353)) (node (lf 48933972254741) (lf 5460875833932270125068) (lf 48933972254741) (lf 48933972254741)) (lf 62129856946281)) (node (node (lf 12819095703) (lf 95668786282536) (lf 12819095703) (lf 12819095703)) (node (lf 12953575607) (lf 1130537656821645332) (lf 12953575607) (lf 12953575607)) (node (lf 14564384969) (lf 91269397528596) (lf 14564384969) (lf 14564384969)) (lf 16577896633))) (node (node (node (lf 1122313) (lf 3309861) (lf 1122313) (lf 1122313)) (node (lf 1044928033423917192) (lf 7822176177757792567324) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128107668906183) (lf 1130533261190987832) (lf 128107668906183) (lf 128107668906183)) (node (lf 1990891) (lf 127557845188696) (lf 1990891) (lf 1990891))) (node (node (lf 25839664226315) (lf 3375457) (lf 25839664226315) (lf 25839664226315)) (node (lf 134702322573477) (lf 9372026945722454507560) (lf 134702322573477) (lf 134702322573477)) (node (lf 12322920488879407054918) (lf 7969624018563054534664) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 15638012073)) (node (node (lf 954862087049461892) (lf 6346436645261274316816) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 864792845495992488) (lf 698140415009931276) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 9002984002601856041108) (lf 7674728317161321299980) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16175177937)) (node (node (lf 123155906789520) (lf 116559775957036) (lf 123155906789520) (lf 123155906789520)) (node (lf 12953575609) (lf 1130533258909286422) (lf 12953575609) (lf 12953575609)) (node (lf 1827027) (lf 108861718052886) (lf 1827027) (lf 1827027)) (lf 15638143161)))) (node (node (node (node (lf 1089541) (lf 1974497) (lf 1089541) (lf 1089541)) (node (lf 1026915284316102788) (lf 109963377180726) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 954875284611965060) (lf 882796796832153638) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 14832804045) (lf 114360215797796) (lf 14832804045) (lf 14832804045))) (node (node (lf 900812293645844612) (lf 3359035) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 130304812884133) (lf 7895990176750040891422) (lf 130304812884133) (lf 130304812884133)) (node (lf 630859) (lf 1130517868967493702) (lf 630859) (lf 630859)) (node (lf 16443547845) (lf 7674737355146901635140) (lf 16443547845) (lf 16443547845))) (node (node (lf 783713206178758790) (lf 3457393) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 65424767508519) (lf 7822338331533634011208) (lf 65424767508519) (lf 65424767508519)) (node (lf 62128917192721) (lf 101164197019656) (lf 62128917192721) (lf 62128917192721)) (lf 1080994218402152652)) (node (node (lf 963870385950048390) (lf 116557896908816) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056371) (lf 738675560569667598) (lf 2056371) (lf 2056371)) (node (lf 119311441649815) (lf 8560027918612425900046) (lf 119311441649815) (lf 119311441649815)) (lf 16443416757))) (node (node (node (lf 11074117765) (lf 3383707) (lf 11074117765) (lf 11074117765)) (node (lf 819750800968704134) (lf 116561655005256) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1646665) (lf 12349300792) (lf 1646665) (lf 1646665)) (node (lf 17114603743) (lf 135251071254566) (lf 17114603743) (lf 17114603743))) (node (node (lf 42333143965709) (lf 3162439) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403384938639) (lf 7822194198753371848744) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082885) (lf 1130534362313244752) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638257863) (lf 8707836094666878156880) (lf 15638257863) (lf 15638257863))) (node (node (lf 14026940553) (lf 3416479) (lf 14026940553) (lf 14026940553)) (node (lf 105015642742935) (lf 1269883) (lf 105015642742935) (lf 105015642742935)) (node (lf 5839167571) (lf 7969885227341442498568) (lf 5839167571) (lf 5839167571)) (lf 132507192090799)) (node (node (lf 14832345237) (lf 98966650126366) (lf 14832345237) (lf 14832345237)) (node (lf 12684992669) (lf 1130494775867523092) (lf 12684992669) (lf 12684992669)) (node (lf 53332287348809) (lf 7969930266636251168782) (lf 53332287348809) (lf 53332287348809)) (lf 16577781975))) (node (node (node (lf 4765048839) (lf 3277079) (lf 4765048839) (lf 4765048839)) (node (lf 101716168335525) (lf 131955757547606) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259970569) (lf 16846274670) (lf 57729259970569) (lf 57729259970569)) (node (lf 15101272273) (lf 118760409858116) (lf 15101272273) (lf 15101272273))) (node (node (lf 112711552868493) (lf 3424599) (lf 112711552868493) (lf 112711552868493)) (node (lf 1482805) (lf 100066832859176) (lf 1482805) (lf 1482805)) (node (lf 8707800064226900869260) (lf 1108013062084804712) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16175145191)) (node (node (lf 10182981046450943836164) (lf 109960827043856) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1405158271937331240) (lf 1130517864806744072) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 119311307530437) (lf 7674512144379207122956) (lf 119311307530437) (lf 119311307530437)) (lf 13577312605488510992464)) (node (node (lf 8191210140077751713934) (lf 109962437656616) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292319) (lf 1130494776001740822) (lf 12819292319) (lf 12819292319)) (node (lf 1008925627905638600) (lf 134150351650836) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 16577798361))) (node (node (node (lf 9740061023700435124228) (lf 3260711) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1400875) (lf 7822203199355556839452) (lf 1400875) (lf 1400875)) (node (lf 128107132035269) (lf 1130538758749208632) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852597349) (lf 129757942218856) (lf 7852597349) (lf 7852597349))) (node (node (lf 2080497675) (lf 3514795) (lf 2080497675) (lf 2080497675)) (node (lf 101716973625493) (lf 7822230229749414133804) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510223437) (lf 6051171642093026263048) (lf 6510223437) (lf 6510223437)) (lf 16040960235)) (node (node (lf 30238650327059) (lf 92368640737296) (lf 30238650327059) (lf 30238650327059)) (node (lf 516147) (lf 10403020812) (lf 516147) (lf 516147)) (node (lf 52232775720983) (lf 7969930265536739541004) (lf 52232775720983) (lf 52232775720983)) (lf 7986913395)) (node (node (lf 1351717) (lf 139649520484396) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 1107970730551590934) (lf 1613893) (lf 1613893)) (node (lf 1728715) (lf 129752439291926) (lf 1728715) (lf 1728715)) (lf 2089211))))) (node (node (node (node (node (lf 155653) (lf 14093884496544902398014) (lf 155653) (lf 155653)) (node (lf 99517413531813) (lf 1425454) (lf 99517413531813) (lf 99517413531813)) (node (lf 11953940565910847266820) (lf 1130504672546062372) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 9224371956932425629850) (lf 7969930271034297679894) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 9740205152083120300036) (lf 3522861) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 11745452171) (lf 112160655638556) (lf 11745452171) (lf 11745452171)) (node (lf 128107668971721) (lf 972885282054144068) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315693605) (lf 134156391448686) (lf 7315693605) (lf 7315693605))) (node (node (lf 96216999387275) (lf 3178857) (lf 96216999387275) (lf 96216999387275)) (node (lf 134702859460757) (lf 9371765740242601426990) (lf 134702859460757) (lf 134702859460757)) (node (lf 5436416017) (lf 9076437670186895654920) (lf 5436416017) (lf 5436416017)) (lf 9224444023324234301610)) (node (node (lf 10256777044238822162438) (lf 7527082309176361648144) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1564861) (lf 891797947766325260) (lf 1564861) (lf 1564861)) (node (lf 47834326425623) (lf 8707836057283482812428) (lf 47834326425623) (lf 47834326425623)) (lf 16577880275))) (node (node (node (lf 1409392645) (lf 3162371) (lf 1409392645) (lf 1409392645)) (node (lf 10847144907794660253702) (lf 1490998) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 6912925767) (lf 1130517866820010022) (lf 6912925767) (lf 6912925767)) (node (lf 6510338135) (lf 134151425392676) (lf 6510338135) (lf 6510338135))) (node (node (lf 2885804043) (lf 3408193) (lf 2885804043) (lf 2885804043)) (node (lf 1062952877763674252) (lf 100066161770526) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128656552321162) (lf 1071965573368102982) (lf 128656552321162) (lf 128656552321162)) (node (lf 7449944167) (lf 8560262135479863541828) (lf 7449944167) (lf 7449944167))) (node (node (lf 44531361882121) (lf 3277173) (lf 44531361882121) (lf 44531361882121)) (node (lf 93696104730989123407757334) (lf 117661166649416) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 132505178579089) (lf 127552476479496) (lf 132505178579089) (lf 132505178579089)) (lf 1080994217999302828)) (node (node (lf 253979) (lf 98966515908636) (lf 253979) (lf 253979)) (node (lf 1548349) (lf 891797947900542990) (lf 1548349) (lf 1548349)) (node (lf 135804653068487) (lf 108861181181966) (lf 135804653068487) (lf 135804653068487)) (lf 69826975031351))) (node (node (node (lf 7231862348606289805445) (lf 3326217) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1384489) (lf 139651399532616) (lf 1384489) (lf 1384489)) (node (lf 48933703852103) (lf 13288824902) (lf 48933703852103) (lf 48933703852103)) (node (lf 1843297) (lf 107764488110136) (lf 1843297) (lf 1843297))) (node (node (lf 86321394720907) (lf 3391821) (lf 86321394720907) (lf 86321394720907)) (node (lf 1071961176664227982) (lf 7379481348182792060968) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130305886871693) (lf 1044953871208480856) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577781959) (lf 8781695128555888640080) (lf 16577781959) (lf 16577781959))) (node (node (lf 12013707411) (lf 3473791) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 1130481580922486792) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16309215443) (lf 8781587002582412951560) (lf 16309215443) (lf 16309215443)) (lf 1144046262788374758)) (node (node (lf 1302559) (lf 116558836432926) (lf 1302559) (lf 1302559)) (node (lf 4362592287) (lf 1130511268542185492) (lf 4362592287) (lf 4362592287)) (node (lf 1549291054346977352) (lf 8560262105793049591822) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 135805995245751))) (node (node (node (lf 10134610055) (lf 3359007) (lf 10134610055) (lf 10134610055)) (node (lf 128104447402121) (lf 1966192) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912455614661) (lf 1130511270958104632) (lf 114912455614661) (lf 114912455614661)) (node (lf 942183) (lf 135253218738246) (lf 942183) (lf 942183))) (node (node (lf 6346382602072256233604) (lf 3342681) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 33538661720085) (lf 109962437656616) (lf 33538661720085) (lf 33538661720085)) (node (lf 5436399631) (lf 1108016360619688046) (lf 5436399631) (lf 5436399631)) (lf 16175145189)) (node (node (lf 99516339626117) (lf 131951059927056) (lf 99516339626117) (lf 99516339626117)) (node (lf 106115288719529) (lf 1130533257969762312) (lf 106115288719529) (lf 106115288719529)) (node (lf 134704738771093) (lf 114358605185036) (lf 134704738771093) (lf 134704738771093)) (lf 16175194349)) (node (node (lf 15100797073) (lf 131952670539816) (lf 15100797073) (lf 15100797073)) (node (lf 1581121) (lf 891797948437413910) (lf 1581121) (lf 1581121)) (node (lf 778315) (lf 9002947938064399990804) (lf 778315) (lf 778315)) (lf 2007225)))) (node (node (node (node (lf 1106053) (lf 9408965512754617893054) (lf 1106053) (lf 1106053)) (node (lf 125906229469349) (lf 112162266251316) (lf 125906229469349) (lf 125906229469349)) (node (lf 112713432342661) (lf 972867689868099620) (lf 112713432342661) (lf 112713432342661)) (node (lf 6510321693) (lf 91270471270436) (lf 6510321693) (lf 6510321693))) (node (node (lf 92918464454789) (lf 3424567) (lf 92918464454789) (lf 92918464454789)) (node (lf 1417261) (lf 9372026939125384740892) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769540) (lf 1130533261996294212) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906709733) (lf 7969930289725995352120) (lf 15906709733) (lf 15906709733))) (node (node (lf 96217938911371) (lf 3309929) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002857885867424759956) (lf 8855355985369596788782) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53331750395977) (lf 82472499068936) (lf 53331750395977) (lf 53331750395977)) (lf 132507057873101)) (node (node (lf 100615985488007) (lf 7527172381168909221904) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056381) (lf 1130522263121756172) (lf 2056381) (lf 2056381)) (node (lf 103367511432038939215151174) (lf 8559955861018387841038) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2007157))) (node (node (node (lf 4630683653) (lf 3285391) (lf 4630683653) (lf 4630683653)) (node (lf 96218610196615) (lf 116561118134336) (lf 96218610196615) (lf 96218610196615)) (node (lf 127007083520135) (lf 1130531060959739942) (lf 127007083520135) (lf 127007083520135)) (node (lf 778327) (lf 107763280150566) (lf 778327) (lf 778327))) (node (node (lf 11476787339) (lf 3547567) (lf 11476787339) (lf 11476787339)) (node (lf 61026049777679) (lf 9371909846634584522782) (lf 61026049777679) (lf 61026049777679)) (node (lf 51132727140421) (lf 972891879123910736) (lf 51132727140421) (lf 51132727140421)) (node (lf 7986864231) (lf 8707800060372300988486) (lf 7986864231) (lf 7986864231))) (node (node (lf 9731956877) (lf 3252619) (lf 9731956877) (lf 9731956877)) (node (lf 105015777091735) (lf 116561923440716) (lf 105015777091735) (lf 105015777091735)) (node (lf 132506252353681) (lf 135249057988616) (lf 132506252353681) (lf 132506252353681)) (lf 8523751535)) (node (node (lf 1269899) (lf 117658213859356) (lf 1269899) (lf 1269899)) (node (lf 4094074909) (lf 1130531059349127182) (lf 4094074909) (lf 4094074909)) (node (lf 8191327264458147414166) (lf 129751902421006) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 13798732086115580952630))) (node (node (node (lf 2617319431) (lf 3162383) (lf 2617319431) (lf 2617319431)) (node (lf 31338833174537) (lf 1671244) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933166964745) (lf 14496784472) (lf 48933166964745) (lf 48933166964745)) (node (lf 1585320401457348696) (lf 127555697705016) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 112710479093899) (lf 3408207) (lf 112710479093899) (lf 112710479093899)) (node (lf 12282405043) (lf 7379508369780556333096) (lf 12282405043) (lf 12282405043)) (node (lf 130306960662733) (lf 1130534362850115672) (lf 130306960662733) (lf 130306960662733)) (node (lf 1908841) (lf 8781695132953935151192) (lf 1908841) (lf 1908841))) (node (node (lf 14161436819) (lf 86871082516496) (lf 14161436819) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 1130494775062216712) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1744981) (lf 9002983960264349253640) (lf 1744981) (lf 1744981)) (lf 1144046262788341934)) (node (node (lf 10551960982613777399830) (lf 1294366) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228243487) (lf 1044920335634071572) (lf 4228243487) (lf 4228243487)) (node (lf 14564384981) (lf 9076870019049658892302) (lf 14564384981) (lf 14564384981)) (lf 2023669))) (node (node (node (lf 13355901063) (lf 3195173) (lf 13355901063) (lf 13355901063)) (node (lf 128105521160329) (lf 86871887822876) (lf 128105521160329) (lf 128105521160329)) (node (lf 119311039013063) (lf 1130517868027969592) (lf 119311039013063) (lf 119311039013063)) (node (lf 1990885) (lf 130855843250256) (lf 1990885) (lf 1990885))) (node (node (lf 7527046286980775231620) (lf 3473755) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 101716973740197) (lf 123156577386536) (lf 101716973740197) (lf 101716973740197)) (node (lf 7449698319) (lf 6124949611188743929864) (lf 7449698319) (lf 7449698319)) (lf 15638241449)) (node (node (lf 810733704834072708) (lf 9371648630159615164432) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12953526453) (lf 698136016963354636) (lf 12953526453) (lf 12953526453)) (node (lf 9003002018649834406084) (lf 134149814779916) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16175194321)) (node (node (lf 15101075613) (lf 105564659515436) (lf 15101075613) (lf 15101075613)) (node (lf 175926223028284) (lf 1130522263792844822) (lf 175926223028284) (lf 175926223028284)) (node (lf 1810635) (lf 91269531746326) (lf 1810635) (lf 1810635)) (lf 1908953)))) (node (node (node (node (lf 1204359) (lf 17114734817) (lf 1204359) (lf 1204359)) (node (lf 125906229436549) (lf 1474612) (lf 125906229436549) (lf 125906229436549)) (node (lf 117111747289221) (lf 11141341222) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101305045) (lf 101166076067876) (lf 15101305045) (lf 15101305045))) (node (node (lf 756683911430455428) (lf 3277113) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 130303739125925) (lf 7379454321087469649950) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262142083443769480) (lf 1107993270875504708) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443613413) (lf 8707908139066776682552) (lf 16443613413) (lf 16443613413))) (node (node (lf 783705509597364358) (lf 3162479) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1499191) (lf 9371846809433940754486) (lf 1499191) (lf 1499191)) (node (lf 62128917192777) (lf 91268592222216) (lf 62128917192777) (lf 62128917192777)) (lf 132507057823917)) (node (node (lf 819742003734659206) (lf 7822338300747308433424) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 2056383) (lf 1130534357749841932) (lf 2056383) (lf 2056383)) (node (lf 122610110881991) (lf 90169483231246) (lf 122610110881991) (lf 122610110881991)) (lf 134706483601589))) (node (node (node (lf 11074084997) (lf 3350935) (lf 11074084997) (lf 11074084997)) (node (lf 100617059360903) (lf 1572928) (lf 100617059360903) (lf 100617059360903)) (node (lf 126457260597382) (lf 1130537658029604902) (lf 126457260597382) (lf 126457260597382)) (node (lf 778271) (lf 127554489745446) (lf 778271) (lf 778271))) (node (node (lf 1155085) (lf 3260741) (lf 1155085) (lf 1155085)) (node (lf 131403384971407) (lf 6715389554328785485864) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928551661581) (lf 1044949471014486096) (lf 59928551661581) (lf 59928551661581)) (node (lf 6912794663) (lf 8781623065464292442182) (lf 6912794663) (lf 6912794663))) (node (node (lf 9731940489) (lf 3449251) (lf 9731940489) (lf 9731940489)) (node (lf 100617327796375) (lf 123159530176596) (lf 100617327796375) (lf 100617327796375)) (node (lf 1080987069898621072) (lf 7969876220142187741192) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 69826438324271)) (node (node (lf 85837127663780156267462668) (lf 92369580261406) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559197) (lf 738675560972320788) (lf 12953559197) (lf 12953559197)) (node (lf 9076798001593970114710) (lf 7674728318260832927758) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17114783975))) (node (node (node (lf 4764852231) (lf 3522833) (lf 4764852231) (lf 4764852231)) (node (lf 57728185999397) (lf 1736788) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535120437257) (lf 15838961772) (lf 44535120437257) (lf 44535120437257)) (node (lf 15101321425) (lf 135252279214136) (lf 15101321425) (lf 15101321425))) (node (node (lf 112709673787525) (lf 3342675) (lf 112709673787525) (lf 112709673787525)) (node (lf 16308953267) (lf 7379517376979811090472) (lf 16308953267) (lf 16308953267)) (node (lf 130305886822541) (lf 1130533264412213352) (lf 130305886822541) (lf 130305886822541)) (lf 13282128667113555558440)) (node (node (lf 46732801122323) (lf 98965710602256) (lf 46732801122323) (lf 46732801122323)) (node (lf 35737953558569) (lf 1130511267736879112) (lf 35737953558569) (lf 35737953558569)) (node (lf 64327403610133) (lf 78074720927756) (lf 64327403610133) (lf 64327403610133)) (lf 62129856946257)) (node (node (lf 14966579351) (lf 98967321215016) (lf 14966579351) (lf 14966579351)) (node (lf 12953575599) (lf 1130538756333289492) (lf 12953575599) (lf 12953575599)) (node (lf 123709622493385) (lf 101165002326036) (lf 123709622493385) (lf 123709622493385)) (lf 2023657))) (node (node (node (lf 22541129293831) (lf 3326245) (lf 22541129293831) (lf 22541129293831)) (node (lf 8560118005452542083208) (lf 92369446043676) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 119310502125705) (lf 1071957876786708536) (lf 119310502125705) (lf 119310502125705)) (node (lf 133056612319460) (lf 130856380121176) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 25840603766799) (lf 3408225) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702322573461) (lf 139649252048936) (lf 134702322573461) (lf 134702322573461)) (node (lf 12322848423588385046542) (lf 8559919828922833928200) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 8855486620552901755048)) (node (node (lf 7822230220957683957892) (lf 6715371526736136437776) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 516157) (lf 738675560435449868) (lf 516157) (lf 516157)) (node (lf 9003002017000365523092) (lf 7969876222341210996748) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16175145169)) (node (node (lf 123158188507292) (lf 117659287601196) (lf 123158188507292) (lf 123158188507292)) (node (lf 1581247) (lf 1071941933532561430) (lf 1581247) (lf 1581247)) (node (lf 1827019) (lf 114359276273686) (lf 1827019) (lf 1827019)) (lf 1108019664322756792)))) (node (node (node (node (lf 872488965) (lf 1974465) (lf 872488965) (lf 872488965)) (node (lf 1026919682362613892) (lf 112162400469046) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1026932878649892996) (lf 1130511269750145062) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 14832803997) (lf 118758262374436) (lf 14832803997) (lf 14832803997))) (node (node (lf 900812294115631238) (lf 3391803) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 130303739076749) (lf 8855220868584682405918) (lf 130303739076749) (lf 130303739076749)) (node (lf 614411) (lf 972886381565771846) (lf 614411) (lf 614411)) (node (lf 16443547813) (lf 7969885260326791331908) (lf 16443547813) (lf 16443547813))) (node (node (lf 1187857) (lf 3482023) (lf 1187857) (lf 1187857)) (node (lf 65424767508503) (lf 8855355999663247949896) (lf 65424767508503) (lf 65424767508503)) (node (lf 101553901350691461164236816) (lf 107761266884616) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 1080994218402152620)) (node (node (lf 963870386419851398) (lf 139647641436176) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1400987) (lf 747682759824424974) (lf 1400987) (lf 1400987)) (node (lf 135804250415255) (lf 91268994875406) (lf 135804250415255) (lf 135804250415255)) (lf 134705544077493))) (node (node (node (lf 13221601413) (lf 3178761) (lf 13221601413) (lf 13221601413)) (node (lf 1035927981531660455) (lf 117661166649416) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 44535120453701) (lf 16845832248) (lf 44535120453701) (lf 44535120453701)) (node (lf 15101321375) (lf 7674728331454972461094) (lf 15101321375) (lf 15101321375))) (node (node (lf 42334217707533) (lf 3211591) (lf 42334217707533) (lf 42334217707533)) (node (lf 855780147877691534) (lf 7895981175048344272936) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130306155323595) (lf 1098992668690514000) (lf 130306155323595) (lf 130306155323595)) (node (lf 15638257831) (lf 8781623070961850581072) (lf 15638257831) (lf 15638257831))) (node (node (lf 936828446616682632) (lf 3359103) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 135802505322663) (lf 138001057775643) (lf 135802505322663) (lf 135802505322663)) (node (lf 12470512451469814947858) (lf 8560181037701221892104) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 132507192058031)) (node (node (lf 12684861581) (lf 100066161770526) (lf 12684861581) (lf 12684861581)) (node (lf 864795044384964764) (lf 10403086356) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 53332287332425) (lf 8560226076996030562318) (lf 53332287332425) (lf 53332287332425)) (lf 16577781943))) (node (node (node (lf 9597689991) (lf 3326231) (lf 9597689991) (lf 9597689991)) (node (lf 92919941079177) (lf 1753174) (lf 92919941079177) (lf 92919941079177)) (node (lf 57730333810761) (lf 16375832692) (lf 57730333810761) (lf 57730333810761)) (node (lf 1843417) (lf 127556503011396) (lf 1843417) (lf 1843417))) (node (node (lf 95118293049477) (lf 3178841) (lf 95118293049477) (lf 95118293049477)) (node (lf 29140480991253) (lf 7527172394363048755240) (lf 29140480991253) (lf 29140480991253)) (node (lf 8707854109071898132620) (lf 1130538761970434152) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 132506789404841)) (node (node (lf 10182981059645083369476) (lf 112159850332176) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1405158271937314856) (lf 972862740790706184) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 134704470319301) (lf 82472767504396) (lf 134704470319301) (lf 134704470319301)) (lf 1657386792662171728)) (node (node (lf 10671595665) (lf 112161460944936) (lf 10671595665) (lf 10671595665)) (node (lf 17114325175) (lf 10403102742) (lf 17114325175) (lf 17114325175)) (node (lf 778333) (lf 135249863294996) (lf 778333) (lf 778333)) (lf 16577798329))) (node (node (node (lf 9740205138888510980100) (lf 3309863) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3154485291) (lf 7822230220953321111580) (lf 3154485291) (lf 3154485291)) (node (lf 114912455598217) (lf 891820488761327684) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047258181) (lf 130857453863016) (lf 7047258181) (lf 7047258181))) (node (node (lf 2080497671) (lf 3539297) (lf 2080497671) (lf 2080497671)) (node (lf 134702591025317) (lf 98967589650476) (lf 134702591025317) (lf 134702591025317)) (node (lf 7583965261) (lf 6124958618387998687240) (lf 7583965261) (lf 7583965261)) (lf 15906726091)) (node (node (lf 47830836371475) (lf 94567664025616) (lf 47830836371475) (lf 47830836371475)) (node (lf 516139) (lf 16845471756) (lf 516139) (lf 516139)) (node (lf 65426915254343) (lf 8560226075896518934540) (lf 65426915254343) (lf 65426915254343)) (lf 7986896979)) (node (node (lf 29140078370853) (lf 105564793733166) (lf 29140078370853) (lf 29140078370853)) (node (lf 46734412161093) (lf 1130538756467507222) (lf 46734412161093) (lf 46734412161093)) (node (lf 2056403) (lf 130851950936086) (lf 2056403) (lf 2056403)) (lf 2056435))))) (node (node (node (node (node (lf 90119) (lf 14093884496544365527102) (lf 90119) (lf 90119)) (node (lf 95119098552453) (lf 139649654702126) (lf 95119098552453) (lf 95119098552453)) (node (lf 11953940565911115702276) (lf 882795697320525860) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1810525) (lf 8560226081394077073430) (lf 1810525) (lf 1810525))) (node (node (lf 92918464454791) (lf 3359023) (lf 92918464454791) (lf 92918464454791)) (node (lf 15772016811) (lf 116558702215196) (lf 15772016811) (lf 15772016811)) (node (lf 119311039013001) (lf 1130522266879852612) (lf 119311039013001) (lf 119311039013001)) (node (lf 7852564549) (lf 135256305746036) (lf 7852564549) (lf 7852564549))) (node (node (lf 87420906365063) (lf 3211625) (lf 87420906365063) (lf 87420906365063)) (node (lf 134702322458773) (lf 105564793733166) (lf 134702322458773) (lf 134702322458773)) (node (lf 7584096337) (lf 81372987424776) (lf 7584096337) (lf 7584096337)) (lf 1941613)) (node (node (lf 100615985488019) (lf 7822230214356251344912) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548467) (lf 936833944040112140) (lf 1548467) (lf 1548467)) (node (lf 65426781003799) (lf 6051198666989325418510) (lf 65426781003799) (lf 65426781003799)) (lf 16577880243))) (node (node (node (lf 2483134469) (lf 3187075) (lf 2483134469) (lf 2483134469)) (node (lf 10847144912192706764806) (lf 139650191573046) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 12027736550504451858438) (lf 972868789379727398) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 794719) (lf 135250937036836) (lf 794719) (lf 794719))) (node (node (lf 9597722763) (lf 3440961) (lf 9597722763) (lf 9597722763)) (node (lf 8707709974640019669132) (lf 9371765731446508404766) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679437) (lf 1130537660177088582) (lf 1679437) (lf 1679437)) (node (lf 7986815079) (lf 8707836088069808390212) (lf 7986815079) (lf 7986815079))) (node (node (lf 10035389073414974177288) (lf 3309941) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 93696104730988573316399126) (lf 131954818023496) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 132506252353737) (lf 129751499767816) (lf 132506252353737) (lf 132506252353737)) (lf 1957999)) (node (node (lf 1286299) (lf 105563585773596) (lf 1286299) (lf 1286299)) (node (lf 4362575925) (lf 1130512367651176462) (lf 4362575925) (lf 4362575925)) (node (lf 122609976533143) (lf 114358739402766) (lf 122609976533143) (lf 122609976533143)) (lf 13798732086116386390102))) (node (node (node (lf 1105927) (lf 3178765) (lf 1105927) (lf 1105927)) (node (lf 31338833174565) (lf 116561923440716) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874311) (lf 16845946950) (lf 57729796874311) (lf 57729796874311)) (node (lf 53332555800657) (lf 108863999754296) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 95117487743115) (lf 3457357) (lf 95117487743115) (lf 95117487743115)) (node (lf 8781505959233624260750) (lf 7822203205952626606120) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510062301381) (lf 1130531064315183192) (lf 121510062301381) (lf 121510062301381)) (node (lf 16577781927) (lf 9003056057440805912656) (lf 16577781927) (lf 16577781927))) (node (node (lf 14161191059) (lf 3506559) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 1130484879457419272) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14430134419) (lf 9002947931467330224136) (lf 14430134419) (lf 14430134419)) (lf 9372026984762366017710)) (node (node (lf 34636696838159) (lf 117658348077086) (lf 34636696838159) (lf 34636696838159)) (node (lf 8523358271) (lf 1130512368053829652) (lf 8523358271) (lf 8523358271)) (node (lf 1549291054346960968) (lf 8707836058382994440206) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 140204310323415))) (node (node (node (lf 11208351879) (lf 3473695) (lf 11208351879) (lf 11208351879)) (node (lf 101716168319113) (lf 139654083887216) (lf 101716168319113) (lf 101716168319113)) (node (lf 119310502125765) (lf 891813891691561016) (lf 119310502125765) (lf 119310502125765)) (node (lf 1594336947366314084) (lf 118761215164496) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 7526974222789667537028) (lf 3359067) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 64324987297813) (lf 9371846801737359360040) (lf 64324987297813) (lf 64324987297813)) (node (lf 7449747471) (lf 1130538762373087342) (lf 7449747471) (lf 7449747471)) (lf 132506789388489)) (node (node (lf 117108525670533) (lf 1179664) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953526455) (lf 1130534357481406472) (lf 12953526455) (lf 12953526455)) (node (lf 134705007206597) (lf 118756651761676) (lf 134705007206597) (lf 134705007206597)) (lf 132507192107217)) (node (node (lf 15101075615) (lf 1376296) (lf 15101075615) (lf 15101075615)) (node (lf 1441187619047702584) (lf 1130512368188047382) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 104576584825608356753915930) (lf 8781695095570539806740) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 16443580633)))) (node (node (node (node (lf 1138821) (lf 2089201) (lf 1138821) (lf 1138821)) (node (lf 99517413499013) (lf 116560312827956) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377215173) (lf 1130522264732368932) (lf 125908377215173) (lf 125908377215173)) (node (lf 6241820749) (lf 7231871364596804927524) (lf 6241820749) (lf 6241820749))) (node (node (lf 110510650499205) (lf 3506487) (lf 110510650499205) (lf 110510650499205)) (node (lf 59926403915789) (lf 6346436652957855711262) (lf 59926403915789) (lf 59926403915789)) (node (lf 7969930299079227113608) (lf 1071964473856475204) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443580645) (lf 8560226100085774745656) (lf 16443580645) (lf 16443580645))) (node (node (lf 96217938911367) (lf 3342697) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002839869819446395028) (lf 7896026217641687826484) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 62128917192781) (lf 7674521149379438624776) (lf 62128917192781) (lf 62128917192781)) (lf 132507057873069)) (node (node (lf 118208171532423) (lf 7896107262643771342864) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564851) (lf 1044920335097200652) (lf 1564851) (lf 1564851)) (node (lf 103367511432038939215151126) (lf 6051207674188580175886) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 13724904574675183108148))) (node (node (node (lf 4630814725) (lf 3293443) (lf 4630814725) (lf 4630814725)) (node (lf 127005338443943) (lf 117660629778496) (lf 127005338443943) (lf 127005338443943)) (node (lf 127008023044231) (lf 1130533259983028262) (lf 127008023044231) (lf 127008023044231)) (node (lf 8523604055) (lf 108862791794726) (lf 8523604055) (lf 8523604055))) (node (node (lf 13624270987) (lf 3178821) (lf 13624270987) (lf 13624270987)) (node (lf 11142328850567594852366) (lf 9372026940224896368670) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59928820162629) (lf 1130522267685158992) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449927719) (lf 8781587036667273412678) (lf 7449927719) (lf 7449927719))) (node (node (lf 9731956873) (lf 3277175) (lf 9731956873) (lf 9731956873)) (node (lf 101717107859607) (lf 131955086458956) (lf 101717107859607) (lf 101717107859607)) (node (lf 1080987069898653896) (lf 7674674271766769500168) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 69826572574767)) (node (node (lf 1286173) (lf 131951865233436) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 1130533258372415502) (lf 4094009373) (lf 4094009373)) (node (lf 9076798002144061571222) (lf 134149948997646) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17114783987))) (node (node (node (lf 4764803079) (lf 3293455) (lf 4764803079) (lf 4764803079)) (node (lf 57728185999399) (lf 139651667968076) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259986953) (lf 16846094424) (lf 57729259986953) (lf 57729259986953)) (node (lf 1585320401457348688) (lf 129754720993336) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 112711552835723) (lf 3457359) (lf 112711552835723) (lf 112711552835723)) (node (lf 12148170899) (lf 7822230227550390878248) (lf 12148170899) (lf 12148170899)) (node (lf 130306155323533) (lf 1130537661385048152) (lf 130306155323533) (lf 130306155323533)) (lf 13282160193960349040712)) (node (node (lf 7748434236364146507923) (lf 92368640737296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 10402988040) (lf 1515577) (lf 1515577)) (node (lf 46734814781461) (lf 9003056017858387312648) (lf 46734814781461) (lf 46734814781461)) (lf 1144045712696983726)) (node (node (lf 10551960982613777399822) (lf 139648580960286) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523341871) (lf 1130531059751780372) (lf 8523341871) (lf 8523341871)) (node (lf 123709622509769) (lf 82473304375316) (lf 123709622509769) (lf 123709622509769)) (lf 16577896681))) (node (node (node (lf 13356032135) (lf 3227941) (lf 13356032135) (lf 13356032135)) (node (lf 828755251310133384) (lf 9371657643955939688476) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128107132035271) (lf 1130522266074546232) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925351) (lf 134154378182736) (lf 1925351) (lf 1925351))) (node (node (lf 7527046286980976582788) (lf 3490139) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 101716973740181) (lf 9371954888128416448552) (lf 101716973740181) (lf 101716973740181)) (node (lf 6375923727) (lf 76974940848136) (lf 6375923727) (lf 6375923727)) (lf 16175145161)) (node (node (lf 954848892909928580) (lf 7526983229984559317008) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12416622761) (lf 698139315498287116) (lf 12416622761) (lf 12416622761)) (node (lf 8117540287063797563540) (lf 135249326424076) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16175177961)) (node (node (lf 15101075601) (lf 109962706092076) (lf 15101075601) (lf 15101075601)) (node (lf 175926223028280) (lf 1044920335768289302) (lf 175926223028280) (lf 175926223028280)) (node (lf 2056413) (lf 101165136543766) (lf 2056413) (lf 2056413)) (lf 1908921)))) (node (node (node (node (lf 1204363) (lf 17114734785) (lf 1204363) (lf 1204363)) (node (lf 810742502202318980) (lf 139650057355316) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 125907840311429) (lf 16845684774) (lf 125907840311429) (lf 125907840311429)) (node (lf 15101305037) (lf 107763145932836) (lf 15101305037) (lf 15101305037))) (node (node (lf 900799099506311300) (lf 3309881) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130303739125901) (lf 7895963155152276619294) (lf 130303739125901) (lf 130303739125901)) (node (lf 8560262142083443753096) (lf 1130538759554515012) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906676933) (lf 8781695115361749106744) (lf 15906676933) (lf 15906676933))) (node (node (lf 783713206245908618) (lf 3285391) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 65424767508531) (lf 117659958689846) (lf 65424767508531) (lf 65424767508531)) (node (lf 53331750363153) (lf 7674593206973476683784) (lf 53331750363153) (lf 53331750363153)) (lf 132507057627309)) (node (node (lf 963857191810515078) (lf 8855355968876922372112) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1466539) (lf 1107970729880502284) (lf 1466539) (lf 1466539)) (node (lf 122610110881943) (lf 7231862345302922264590) (lf 122610110881943) (lf 122610110881943)) (lf 16443547861))) (node (node (node (lf 13221568645) (lf 3482023) (lf 13221568645) (lf 13221568645)) (node (lf 127005875364007) (lf 139650862661696) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035945575462789254) (lf 1107976778201088038) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 8523603999) (lf 130853024677926) (lf 8523603999) (lf 8523603999))) (node (node (lf 42332338626571) (lf 3293509) (lf 42332338626571) (lf 42332338626571)) (node (lf 105015105872015) (lf 7379472340983537303592) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939109294114947140) (lf 1130531063778312272) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040927463) (lf 8781695123058330501190) (lf 16040927463) (lf 16040927463))) (node (node (lf 114908697043081) (lf 3187075) (lf 114908697043081) (lf 114908697043081)) (node (lf 135801968418983) (lf 139654083887216) (lf 135801968418983) (lf 135801968418983)) (node (lf 8855446076609772716176) (lf 8560172030501967134728) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 8523735087)) (node (node (lf 10537312397) (lf 94568603549726) (lf 10537312397) (lf 10537312397)) (node (lf 12685058221) (lf 1130493676355878932) (lf 12685058221) (lf 12685058221)) (node (lf 1777753) (lf 7674737325460087685134) (lf 1777753) (lf 1777753)) (lf 17114783959))) (node (node (node (lf 2617434119) (lf 3195157) (lf 2617434119) (lf 2617434119)) (node (lf 57727112224777) (lf 139652204838996) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745221) (lf 16846258284) (lf 57730333745221) (lf 57730333745221)) (node (lf 1843423) (lf 108864805060676) (lf 1843423) (lf 1843423))) (node (node (lf 95118293082253) (lf 3391829) (lf 95118293082253) (lf 95118293082253)) (node (lf 16308920467) (lf 7896026211044618059816) (lf 16308920467) (lf 16308920467)) (node (lf 8707854109071898132676) (lf 1130534363923857512) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 13282160193960348811304)) (node (node (lf 29139004465157) (lf 100065222246416) (lf 29139004465157) (lf 29139004465157)) (node (lf 35737953542185) (lf 1130512367248523272) (lf 35737953542185) (lf 35737953542185)) (node (lf 64327135043605) (lf 9076437672385918910476) (lf 64327135043605) (lf 64327135043605)) (lf 62129856913489)) (node (node (lf 12819095695) (lf 100066832859176) (lf 12819095695) (lf 12819095695)) (node (lf 12953575583) (lf 1130493676490096662) (lf 12953575583) (lf 12953575583)) (node (lf 14564368585) (lf 114359142055956) (lf 14564368585) (lf 14564368585)) (lf 2023641))) (node (node (node (lf 40133315338247) (lf 3162407) (lf 40133315338247) (lf 40133315338247)) (node (lf 1044936279962468488) (lf 9371702679952213475356) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128106595147913) (lf 1130534360702631992) (lf 128106595147913) (lf 128106595147913)) (node (lf 1876069) (lf 134154915053656) (lf 1876069) (lf 1876069))) (node (node (lf 2080514063) (lf 3473761) (lf 2080514063) (lf 2080514063)) (node (lf 103916265447589) (lf 6641611587432091074604) (lf 103916265447589) (lf 103916265447589)) (node (lf 12322920488879407054862) (lf 9076428662987640897544) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 1925227)) (node (node (lf 954862087519248516) (lf 7822176171160722800656) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 499755) (lf 747682759690207244) (lf 499755) (lf 499755)) (node (lf 9003002018649834291348) (lf 8560172032700990390284) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1085498367919587536)) (node (node (lf 123158188507280) (lf 131952938975276) (lf 123158188507280) (lf 123158188507280)) (node (lf 12953559225) (lf 1130534358420930582) (lf 12953559225) (lf 12953559225)) (node (lf 2056415) (lf 118757322850326) (lf 2056415) (lf 2056415)) (lf 2056315)))) (node (node (node (node (lf 1409359877) (lf 1843393) (lf 1409359877) (lf 1409359877)) (node (lf 1026919682631049348) (lf 117659958689846) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1026937276696404100) (lf 891803996086911014) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 14832738461) (lf 127554355527716) (lf 14832738461) (lf 14832738461))) (node (node (lf 900812294115631236) (lf 3506491) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 846771849111306380) (lf 98966650126366) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15772262603) (lf 1130522267014070342) (lf 15772262603) (lf 15772262603)) (node (lf 15369543845) (lf 8560181070686570725444) (lf 15369543845) (lf 15369543845))) (node (node (lf 9346855575561) (lf 3539313) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424633159703) (lf 7896161336625625464904) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709085556937) (lf 108860778528776) (lf 123709085556937) (lf 123709085556937)) (lf 8855504637150434525356)) (node (node (lf 7896026205551422750854) (lf 86871887822876) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056363) (lf 10403037198) (lf 2056363) (lf 2056363)) (node (lf 135804116164807) (lf 8560036925811680657422) (lf 135804116164807) (lf 135804116164807)) (lf 1103514964915290292))) (node (node (node (lf 11074183301) (lf 3211529) (lf 11074183301) (lf 11074183301)) (node (lf 1035923583082487942) (lf 123158724870216) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 48933166964805) (lf 13154607172) (lf 48933166964805) (lf 48933166964805)) (node (lf 17114587351) (lf 7969930279830390702118) (lf 17114587351) (lf 17114587351))) (node (node (lf 42334217805837) (lf 3260743) (lf 42334217805837) (lf 42334217805837)) (node (lf 1071961176664260774) (lf 8855211866882985787432) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 114912724082829) (lf 1130537660848177232) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577847527) (lf 9002983999846767853648) (lf 16577847527) (lf 16577847527))) (node (node (lf 1204243) (lf 3383707) (lf 1204243) (lf 1204243)) (node (lf 135802505322647) (lf 138005219033115) (lf 135802505322647) (lf 135802505322647)) (node (lf 14430150867) (lf 7969930263337716285448) (lf 14430150867) (lf 14430150867)) (lf 140203907735727)) (node (node (lf 14832345229) (lf 105563719991326) (lf 14832345229) (lf 14832345229)) (node (lf 1564735) (lf 16845537300) (lf 1564735) (lf 1564735)) (node (lf 12691792317210438565960) (lf 8781587005880947834894) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 16577650871))) (node (node (node (lf 10134560903) (lf 3375389) (lf 10134560903) (lf 10134560903)) (node (lf 128104447402149) (lf 139652339056726) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933703852041) (lf 16846323828) (lf 48933703852041) (lf 48933703852041)) (node (lf 1843409) (lf 114362497499206) (lf 1843409) (lf 1843409))) (node (node (lf 112710479093893) (lf 3211609) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339638464533) (lf 7822320299542938452008) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854107422429315212) (lf 1130534364192292972) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 15638257865)) (node (node (lf 99516339626131) (lf 116557896908816) (lf 99516339626131) (lf 99516339626131)) (node (lf 106115288719541) (lf 1130522262853320712) (lf 106115288719541) (lf 106115288719541)) (node (lf 117112149942421) (lf 90169349013516) (lf 117112149942421) (lf 117112149942421)) (lf 1657386792662138960)) (node (node (lf 12953313437) (lf 116559507521576) (lf 12953313437) (lf 12953313437)) (node (lf 12819226783) (lf 16845553686) (lf 12819226783) (lf 12819226783)) (node (lf 761931) (lf 7969930269934786052116) (lf 761931) (lf 761931)) (lf 16577667257))) (node (node (node (lf 79791760605864921497911300) (lf 3326247) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11745468587) (lf 8855256896282189807644) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906181) (lf 1130512371275055172) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047258149) (lf 134155988795496) (lf 7047258149) (lf 7047258149))) (node (node (lf 3154370575) (lf 3162467) (lf 3154370575) (lf 3154370575)) (node (lf 134702591025301) (lf 100067101294636) (lf 134702591025301) (lf 134702591025301)) (node (lf 5436448785) (lf 78074452492296) (lf 5436448785) (lf 5436448785)) (lf 15906726059)) (node (node (lf 47832446984211) (lf 7822203192758487072784) (lf 47832446984211) (lf 47832446984211)) (node (lf 516123) (lf 828747552983023628) (lf 516123) (lf 516123)) (node (lf 48934106488855) (lf 9002947933666353479692) (lf 48934106488855) (lf 48934106488855)) (lf 16577896691)) (node (node (lf 10773348923201055662084) (lf 112161863598126) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 11953940565911115726917) (lf 1130494776941264932) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 1728667) (lf 134150485868566) (lf 1728667) (lf 1728667)) (lf 2056427))))) (node (node (node (node (node (lf 155655) (lf 115457101795695841518534718) (lf 155655) (lf 155655)) (node (lf 125905692598437) (lf 100067638165556) (lf 125905692598437) (lf 125905692598437)) (node (lf 117111747322053) (lf 1130511269615927332) (lf 117111747322053) (lf 117111747322053)) (node (lf 6510321749) (lf 8781587010278994346006) (lf 6510321749) (lf 6510321749))) (node (node (lf 110510650499207) (lf 3522863) (lf 110510650499207) (lf 110510650499207)) (node (lf 15771984011) (lf 9371909845535072895004) (lf 15771984011) (lf 15771984011)) (node (lf 128107132035209) (lf 1044942876092203076) (lf 128107132035209) (lf 128107132035209)) (node (lf 7852564517) (lf 7674728341350577111096) (lf 7852564517) (lf 7852564517))) (node (node (lf 96216999387271) (lf 3228009) (lf 96216999387271) (lf 96216999387271)) (node (lf 6936804533563976614036) (lf 8855337970971087274030) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510223377) (lf 7674512142180183867400) (lf 6510223377) (lf 6510223377)) (lf 62129722466349)) (node (node (lf 118208171532435) (lf 7896026197850478526480) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548459) (lf 1130517865075179532) (lf 1548459) (lf 1548459)) (node (lf 65427317907527) (lf 81373390077966) (lf 65427317907527) (lf 65427317907527)) (lf 16309182643))) (node (node (node (lf 4630618117) (lf 3195139) (lf 4630618117) (lf 4630618117)) (node (lf 10847144912193109417990) (lf 109964048269376) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 127008023060679) (lf 1130522264866586662) (lf 127008023060679) (lf 127008023060679)) (node (lf 8523620447) (lf 8560262117887677497380) (lf 8523620447) (lf 8523620447))) (node (node (lf 11476770955) (lf 3506497) (lf 11476770955) (lf 11476770955)) (node (lf 1062952877763625100) (lf 8855355976573503766558) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 44535388921925) (lf 1107994370387132486) (lf 44535388921925) (lf 44535388921925)) (node (lf 7047274567) (lf 7969930297422576746566) (lf 7047274567) (lf 7047274567))) (node (node (lf 1225023080250851340) (lf 3342709) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 101717107957927) (lf 9372026963314640552008) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709085524113) (lf 130851011411976) (lf 123709085524113) (lf 123709085524113)) (lf 69826572574827)) (node (node (lf 1302683) (lf 109961632350236) (lf 1302683) (lf 1302683)) (node (lf 4362575917) (lf 1130517865209397262) (lf 4362575917) (lf 4362575917)) (node (lf 135804116066455) (lf 118756785979406) (lf 135804116066455) (lf 135804116066455)) (lf 13798732086116386258998))) (node (node (node (lf 1006706695) (lf 3195149) (lf 1006706695) (lf 1006706695)) (node (lf 22542605918217) (lf 117661435084876) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120453641) (lf 13959913552) (lf 44535120453641) (lf 44535120453641)) (node (lf 12986944728738600517712) (lf 114361557975096) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 112709673787531) (lf 3539277) (lf 112709673787531) (lf 112709673787531)) (node (lf 1466419) (lf 8855220874082240544808) (lf 1466419) (lf 1466419)) (node (lf 130306155323589) (lf 1130533263338471512) (lf 130306155323589) (lf 130306155323589)) (node (lf 15503777959) (lf 9076843033735778336848) (lf 15503777959) (lf 15503777959))) (node (node (lf 12013723795) (lf 3539327) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 1130485978969063432) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16309182611) (lf 9076734907762302648328) (lf 16309182611) (lf 16309182611)) (lf 1080995317913796782)) (node (node (lf 52228882882575) (lf 123155906297886) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228309023) (lf 1130517865612050452) (lf 4228309023) (lf 4228309023)) (node (lf 123709622509781) (lf 8781623034677966864398) (lf 123709622509781) (lf 123709622509781)) (lf 140204310192311))) (node (node (node (lf 13355835527) (lf 3490079) (lf 13355835527) (lf 13355835527)) (node (lf 128105521160357) (lf 2080894) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595147973) (lf 1130512370469748792) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892581) (lf 127557308317776) (lf 1892581) (lf 1892581))) (node (node (lf 7527046280383705464964) (lf 3391835) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93091568025198314593337380) (lf 7822338313941447966760) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7449698375) (lf 1130538762775740532) (lf 7449698375) (lf 7449698375)) (lf 132506789388457)) (node (node (lf 117110136348821) (lf 139647641436176) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416639145) (lf 1130537656016338952) (lf 12416639145) (lf 12416639145)) (node (lf 121510330671253) (lf 127552744914956) (lf 121510330671253) (lf 121510330671253)) (lf 16175194345)) (node (node (lf 12953297041) (lf 139649252048936) (lf 12953297041) (lf 12953297041)) (node (lf 1441187619047702584) (lf 936833944711200790) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1827037) (lf 90170020102166) (lf 1827037) (lf 1827037)) (lf 16443580601)))) (node (node (node (node (lf 1204357) (lf 2089185) (lf 1204357) (lf 1204357)) (node (lf 125906229502117) (lf 117659824472116) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907571875973) (lf 1130537657895387172) (lf 125907571875973) (lf 125907571875973)) (node (lf 6241820701) (lf 7969741127546529169444) (lf 6241820701) (lf 6241820701))) (node (node (lf 110512261111941) (lf 3178809) (lf 110512261111941) (lf 110512261111941)) (node (lf 11068532865973856059404) (lf 6420223629252828135454) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8560226109437932765320) (lf 1130534361507938372) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638241477) (lf 8707800052675719594040) (lf 15638241477) (lf 15638241477))) (node (node (lf 6420178585566483398790) (lf 3195245) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9002857884217955877012) (lf 7822320306140008218676) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53331750395921) (lf 90169080578056) (lf 53331750395921) (lf 53331750395921)) (lf 130307900154029)) (node (node (lf 118209782210711) (lf 8855337954478412857360) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564843) (lf 1130531059214909452) (lf 1564843) (lf 1564843)) (node (lf 119311441748167) (lf 82472901722126) (lf 119311441748167) (lf 119311441748167)) (lf 16443662549))) (node (node (node (lf 9463472261) (lf 3318163) (lf 9463472261) (lf 9463472261)) (node (lf 127005875314855) (lf 123158187999296) (lf 127005875314855) (lf 127005875314855)) (node (lf 126458200129735) (lf 1071947981182058534) (lf 126458200129735) (lf 126458200129735)) (node (lf 6376054815) (lf 114360350015526) (lf 6376054815) (lf 6376054815))) (node (node (lf 13624500363) (lf 3195205) (lf 13624500363) (lf 13624500363)) (node (lf 96218744414351) (lf 139648580960286) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535388872717) (lf 1044949469739221019) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986798663) (lf 9076734941847163109446) (lf 7986798663) (lf 7986798663))) (node (node (lf 114908697059465) (lf 3309943) (lf 114908697059465) (lf 114908697059465)) (node (lf 135802102669479) (lf 9372026965513663807564) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008921229187940496) (lf 7305793433487435923464) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 7584210991)) (node (node (lf 10478164998020038606868) (lf 1277980) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953559221) (lf 1130537656418992142) (lf 12953559221) (lf 12953559221)) (node (lf 9076770979996205891734) (lf 135249460641806) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16577880279))) (node (node (node (lf 1543626759) (lf 3408145) (lf 1543626759) (lf 1543626759)) (node (lf 57727112241161) (lf 117661971955796) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933703852101) (lf 15570526312) (lf 48933703852101) (lf 48933703852101)) (node (lf 1585320401457315920) (lf 130854232637496) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 86321394720901) (lf 3539279) (lf 86321394720901) (lf 86321394720901)) (node (lf 16308936883) (lf 7896017203845363302440) (lf 16308936883) (lf 16308936883)) (node (lf 130306960629957) (lf 1108004265991782488) (lf 130306960629957) (lf 130306960629957)) (lf 13282160193960349040680)) (node (node (lf 1220629) (lf 94567664025616) (lf 1220629) (lf 1220629)) (node (lf 35737953558581) (lf 16845438984) (lf 35737953558581) (lf 35737953558581)) (node (lf 64327403610181) (lf 9076842994153359736840) (lf 64327403610181) (lf 64327403610181)) (lf 1974385)) (node (node (lf 10671546511) (lf 94569274638376) (lf 10671546511) (lf 10671546511)) (node (lf 8523341855) (lf 1130533258775068692) (lf 8523341855) (lf 8523341855)) (node (lf 15101272279) (lf 90169885884436) (lf 15101272279) (lf 15101272279)) (lf 16577896665))) (node (node (node (lf 7305658333200028598407) (lf 3260709) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1044936279962468516) (lf 6346436651858344083484) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 114912455614601) (lf 1130531062167699512) (lf 114912455614601) (lf 114912455614601)) (node (lf 1990887) (lf 135253889826896) (lf 1990887) (lf 1990887))) (node (node (lf 1171471) (lf 3318163) (lf 1171471) (lf 1171471)) (node (lf 99517816152213) (lf 131952670539816) (lf 99517816152213) (lf 99517816152213)) (node (lf 7449665551) (lf 7674476113383164837896) (lf 7449665551) (lf 7449665551)) (lf 16175145129)) (node (node (lf 954862087519248530) (lf 9371657637358869921808) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12953526441) (lf 1130484879725854732) (lf 12953526441) (lf 12953526441)) (node (lf 9003002018649834406036) (lf 7674674273965792755724) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 132507057856721)) (node (node (lf 105563720745104) (lf 112161729380396) (lf 105563720745104) (lf 105563720745104)) (node (lf 175926223011896) (lf 1130531059885998102) (lf 175926223011896) (lf 175926223011896)) (node (lf 1810587) (lf 107762206408726) (lf 1810587) (lf 1810587)) (lf 1777849)))) (node (node (node (node (lf 80273610948740) (lf 17114603713) (lf 80273610948740) (lf 80273610948740)) (node (lf 1026919682631073957) (lf 105565330604086) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1026937276964864197) (lf 1130504672680280102) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 15101304989) (lf 108862657576996) (lf 15101304989) (lf 15101304989))) (node (node (lf 7379454313395251101828) (lf 3326265) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 103915460010125) (lf 6641602572536254922782) (lf 103915460010125) (lf 103915460010125)) (node (lf 1663051) (lf 936857584546742342) (lf 1663051) (lf 1663051)) (node (lf 15906676901) (lf 8781713129760258621496) (lf 15906676901) (lf 15906676901))) (node (node (lf 783713206245908614) (lf 3375473) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 31339772698647) (lf 139650191573046) (lf 31339772698647) (lf 31339772698647)) (node (lf 62127843385361) (lf 7969741112153366380552) (lf 62127843385361) (lf 62127843385361)) (lf 130307497500845)) (node (node (lf 963870386419851410) (lf 112159850332176) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1466523) (lf 1130538755796418572) (lf 1466523) (lf 1466523)) (node (lf 135804250415303) (lf 7969732108252646506510) (lf 135804250415303) (lf 135804250415303)) (lf 16443547829))) (node (node (node (lf 10000375941) (lf 3547567) (lf 10000375941) (lf 10000375941)) (node (lf 127005338427527) (lf 112163608428616) (lf 127005338427527) (lf 127005338427527)) (node (lf 126458200121478) (lf 1130538757541249062) (lf 126458200121478) (lf 126458200121478)) (node (lf 15101321431) (lf 134151559610406) (lf 15101321431) (lf 15101321431))) (node (node (lf 24740957921293) (lf 3342661) (lf 24740957921293) (lf 24740957921293)) (node (lf 131404458746023) (lf 7527046293573482151976) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344827939109294114947084) (lf 1071971070926241872) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577798375) (lf 8560262142076933308496) (lf 16577798375) (lf 16577798375))) (node (node (lf 14026940557) (lf 3219847) (lf 14026940557) (lf 14026940557)) (node (lf 135801968418967) (lf 85221547401228) (lf 135801968418967) (lf 135801968418967)) (node (lf 1728595) (lf 7674737322161552801800) (lf 1728595) (lf 1728595)) (lf 110621361578709332567834670)) (node (node (lf 12684861589) (lf 95668115193886) (lf 12684861589) (lf 12684861589)) (node (lf 12685058205) (lf 747682760227078164) (lf 12685058205) (lf 12685058205)) (node (lf 53332287348821) (lf 7969885230639977381902) (lf 53332287348821) (lf 53332287348821)) (lf 17114783927))) (node (node (node (lf 4764917767) (lf 3162391) (lf 4764917767) (lf 4764917767)) (node (lf 57728185999369) (lf 123159664394326) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933166948361) (lf 15973179502) (lf 48933166948361) (lf 48933166948361)) (node (lf 15101305041) (lf 114362363281476) (lf 15101305041) (lf 15101305041))) (node (node (lf 112710479126669) (lf 3359063) (lf 112710479126669) (lf 112710479126669)) (node (lf 1089971177462849682) (lf 8264961092519480180776) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 8117504253868195217548) (lf 1130537662458789992) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 13282160193960214593576)) (node (node (lf 46732801187861) (lf 105562780467216) (lf 46732801187861) (lf 46732801187861)) (node (lf 1405154423445291048) (lf 936833943771676680) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 102762974726248130400518164) (lf 7231790286609372577804) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 62129722695761)) (node (node (lf 14966579343) (lf 105564391079976) (lf 14966579343) (lf 14966579343)) (node (lf 12819292335) (lf 747682760361295894) (lf 12819292335) (lf 12819292335)) (node (lf 15101272265) (lf 118757188632596) (lf 15101272265) (lf 15101272265)) (lf 2023609))) (node (node (node (lf 40134926016521) (lf 3211559) (lf 40134926016521) (lf 40134926016521)) (node (lf 1044936279962452104) (lf 94568469331996) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 119311039013061) (lf 1130537659237564472) (lf 119311039013061) (lf 119311039013061)) (node (lf 7315726437) (lf 135254426697816) (lf 7315726437) (lf 7315726437))) (node (node (lf 3154255887) (lf 3490145) (lf 3154255887) (lf 3154255887)) (node (lf 103916265447573) (lf 7822203208151649861676) (lf 103916265447573) (lf 103916265447573)) (node (lf 1712209) (lf 5460875831733246869512) (lf 1712209) (lf 1712209)) (lf 7449976939)) (node (node (lf 1237015) (lf 7895963147455695224848) (lf 1237015) (lf 1237015)) (node (lf 499739) (lf 1130494775330652172) (lf 499739) (lf 499739)) (node (lf 1761367) (lf 7674737324360576057356) (lf 1761367) (lf 1761367)) (lf 1990771)) (node (node (lf 123158188490896) (lf 1409068) (lf 123158188490896) (lf 123158188490896)) (node (lf 1581241) (lf 1130537656955863062) (lf 1581241) (lf 1581241)) (node (lf 1826971) (lf 127553416003606) (lf 1826971) (lf 1826971)) (lf 1040507)))) (node (node (node (node (lf 2483101701) (lf 16175079617) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 123157516910646) (lf 1368103) (lf 1368103)) (node (lf 1026937276964839556) (lf 1130512369261789222) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1008927826794610844) (lf 129753378816036) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 1138699) (lf 3350935) (lf 1138699) (lf 1138699)) (node (lf 1062952877763674276) (lf 7379517371482252951582) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 13758980235) (lf 1044943975603830854) (lf 13758980235) (lf 13758980235)) (node (lf 9003074085041038983332) (lf 7969930296323065118788) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 44531361898509) (lf 3178869) (lf 44531361898509) (lf 44531361898509)) (node (lf 93694038668630720082395158) (lf 116561655005256) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 132505178579145) (lf 114358336749576) (lf 132505178579145) (lf 132505178579145)) (lf 1080994218401956012)) (node (node (lf 1269787) (lf 92369446043676) (lf 1269787) (lf 1269787)) (node (lf 2056347) (lf 16845488142) (lf 2056347) (lf 2056347)) (node (lf 118211661586583) (lf 101164599672846) (lf 118211661586583) (lf 118211661586583)) (lf 2023543))) (node (node (node (lf 13221666949) (lf 3260681) (lf 13221666949) (lf 13221666949)) (node (lf 1035927981128999046) (lf 131954818023496) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 57729259987013) (lf 16845930564) (lf 57729259987013) (lf 57729259987013)) (node (lf 14967038111) (lf 8560226090190170095654) (lf 14967038111) (lf 14967038111))) (node (node (lf 80999653353768227677749252) (lf 3293511) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1071952929991475342) (lf 94569274638376) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130305886871749) (lf 1107999867945271376) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040911047) (lf 9076770976141740277840) (lf 16040911047) (lf 16040911047))) (node (node (lf 1543675923) (lf 3408255) (lf 1543675923) (lf 1543675923)) (node (lf 135801968320663) (lf 135250333098102) (lf 135801968320663) (lf 135801968320663)) (node (lf 16309199059) (lf 8560226073697495678984) (lf 16309199059) (lf 16309199059)) (lf 140203773485231)) (node (node (lf 14832607389) (lf 109961766567966) (lf 14832607389) (lf 14832607389)) (node (lf 4362592311) (lf 1130504671472320532) (lf 4362592311) (lf 4362592311)) (node (lf 1549291054346977364) (lf 9002947934765865107470) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 140204310421719))) (node (node (node (lf 11208302727) (lf 3391773) (lf 11208302727) (lf 11208302727)) (node (lf 101716168335497) (lf 131956428636256) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729796874249) (lf 16510050422) (lf 57729796874249) (lf 57729796874249)) (node (lf 843877) (lf 118760544075846) (lf 843877) (lf 843877))) (node (node (lf 112711552835717) (lf 3277145) (lf 112711552835717) (lf 112711552835717)) (node (lf 64325255864357) (lf 7896107275837910876200) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707854109071898083468) (lf 1130537662727225452) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 15638257833)) (node (node (lf 117108525670547) (lf 117657408552976) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107974313) (lf 1044920334828765192) (lf 101717107974313) (lf 101717107974313)) (node (lf 134704738771141) (lf 101164465455116) (lf 134704738771141) (lf 134704738771141)) (lf 1657386792527921232)) (node (node (lf 15100797085) (lf 117659019165736) (lf 15100797085) (lf 15100797085)) (node (lf 17114325167) (lf 1130504671606538262) (lf 17114325167) (lf 17114325167)) (node (lf 1007709) (lf 8560226080294565445652) (lf 1007709) (lf 1007709)) (lf 2007273))) (node (node (node (lf 9740205152082650513412) (lf 3391789) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11611234443) (lf 9371765730346996776988) (lf 11611234443) (lf 11611234443)) (node (lf 119310502109321) (lf 936856485035114564) (lf 119310502109321) (lf 119310502109321)) (node (lf 7852630117) (lf 130857722298476) (lf 7852630117) (lf 7852630117))) (node (node (lf 81604190059559036492267526) (lf 3195235) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 103915996881045) (lf 139649520484396) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510223433) (lf 7674485120582419595272) (lf 6510223433) (lf 6510223433)) (lf 16040943819)) (node (node (lf 47832447049751) (lf 8855220860888101011472) (lf 47832447049751) (lf 47832447049751)) (node (lf 1007679) (lf 1130504670935449612) (lf 1007679) (lf 1007679)) (node (lf 65426915254295) (lf 9076734909961325903884) (lf 65426915254295) (lf 65426915254295)) (lf 16443662547)) (node (node (lf 10773348927599102173188) (lf 117659421818926) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 11953868503918762827780) (lf 11007123492) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 2056395) (lf 135249997512726) (lf 2056395) (lf 2056395)) (lf 2089087))))))
set_option maxRecDepth 524288 in
private def p35226 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xae408980ab002a003408b81d703aa2f745ed807104ee20ac0db8873066a0e82415cdf50aee2f745ed882b066a1f1c1d0874905fe1d940b98df90a9612cc78e4873868a16b416588358a7a05c2415c3450b5a0b2c29e817280e71b1c0df811b0092012c0268047008a363c7a68f7f086e11ac2318df70aee37d46f7882b022e044c11e80ab037e012403a80731bee3ddc6e680471b1e07545ed88731bce09647b7482b837e01240238d8f00e601d415782b50d462f745ed8f171ee221cc0ac84b30a9e379c6e68df91bfa00f4182869304360874114829907420ece0a18780837f048c02681bf07663972412c55b0aca180a1d9c04b009a06fc71681bf009a011c6d18045023606fc091807300ea012402680471886311462083b28cc302ac157810e8767073c7c28f33055e0ad41998229074227644d986330392219441a88cd09e612644ed851d03ea0ecc0f84657911e224c412882b125224243d486610da506fe091804b037e195c7174f91839e06547c7c01502213dd60fa861703dd195e0df804b008e195c6cd4f7180023dc232bc1bf0236012c02281cf1e263e040888f6b002a06542d2859f182a180c7188045039e046c0888015032a15dc0df80750096011c32b81f1037237440ac8f909ee70b4c1d04f698f321fca7b1c2cb06853d8601f817091233e1c44848df8b3210da0dfc1bf024601cc08d8047008a36947b08f8506720cfc0e786c7057208a47b18819103607d22e0c82b11be17027b1ce6b13c610dc2d2872b0952279a7b0c1bf0246011c0228f8e9eab06947b44daf82820662405c3a71dad12a63fc880a837f046c0238045037e2e7c5ce84a91f2a3682254c047037e1b1c0398075008a10cc21b85a71ee636ba0dfc6c70236011c02281cf1f0a3dac7b08433086e0abc15a84630b4a167c2548c3f0c06195c7998333037e07c2254c0450d8e10dc2d3843308c6046c7c28f7f039e3dac091807300ea02cc024804d008e3dd411489b3034618cc0e48865106a233427984a913b63cd40f88f631ea93e6602080169f2f14f43014f9588c610cc21886670cda16942cf8f950c0612e4251800d08353e5632b84c50a5d3e4e2338f7c9f2338ac6098d9b182a118c0e781111ed610cc218800d0cce16942cf841b083a18643014f8f82363ccc6d24f1984fa0a72492c00700023c6242ac93710a9244e49a8912905f20bc4924f8d8d3a010420d4f8b91de22d27c4c1cf0326005408741598aa2001c00081589e33056c78c85c09f0f24dc4354f85839e04520dfc1bf07413e0e1a789d29f03166423584309eff11b47bec6b908653dee2cc846b08693dbe0248df717ba01c413b8f6f007a152c2a78dfd060a1a6c10e817102ea0ee47bcc14307413dde2a88f6e9eeb048c03980750236012c0268047008a3ccc6d18d9b0d8e10cc21b85a71b5e36947b9c00108d611b46d38da90cf61a947a880bb0da62414414886b115e07f42018d930a9615442a78d871b5a05047abc03d060a05c2799c1cf1ead21ce351867b00023ccc36980bb121a07f4419c83310e502c60d580b09edf000433d86a31edd3dc633d8f6f8da63c5420141598b823c7446e8937017221540ac4f6d922a237a3c0c78105ad3dae05681109ed3180c1c581c09eab18740d284a5008a11b421b85a50b4e167c301849f02223d527b3c6bf1ecb1b1c15e4f6398a23d446304f619e262e727afc2f10d361e043ce4f5d840a005a7a1c23f0d761b1c24848639e86218a7adc72505813d667948864907320e44314f57822200540c94943928623327aacda91ea236ba7a9c6f90e853d463528f169e9f1fe412086c10d8a202a7a6cdf11bd63d2e36384329e931b1411f4f47828e064a7a2c14103253d0e49e88f09e8305940af80169e7f09f41604f3d8c3215b279dc6c3086d3ce636384369e6f1b1c1204f358c2a147426b484992562122799c6a31e2d232649e88c8922324ac4884f318c2a135a78ccf1910a93cbe49b88ae9e5b1b1c11f48d7927a235a795c85f11e53ca641a88cc90ff24e443f483990723c9e478864c9e4b273451a81dd13613c8e45a88ef10e13c861d88f009e3f1bc424a4f1d80020ffc2e08f1b915e3c6649b88dc9e2f000433d84010da63c56457893712093c4e0d381ab02213c4637c871a922f245c3ad4f0f8d7a1d0a786c27d05793c2e13e8717040e0a7a784c66f0ce21d0a783c6670cd21d0a49dc75d122f24ec49e89169e0b05a42098574923320d448c4f038fee18c439588009e0309f41514ed78fee1cac76b4eff893e180a77ec06302213bee41a8851024d3be6451885f9272217a77bc203076a0a7277ac8a3111324e444444bd897a180a779c2cb1de309f41da83a09ddf1a6420e474b926a21d23a4c7490cda1d2a776c0f51dbd045608a8011022d251e4a388a987ce20de41b88a8910f20dc44348fd904a23f433249439236250a442c93d11093bae0a080169dd314f42b74ee780b6044276fc7f71dbd3b960d183c307d60734771c8a11dc324f44314edf8c66068c39583cf100a073476ec94510cf23e44334edb927a24ea76cc3b5053d3b5e1e28631100a3b561f58ed3927624f4450484f834202dc0d8812710be24e44274ed18a0a0fbe312864c87db0fbc1b983ec9d9f068430583a9035d3b360d186290786072a328c49d09a9193e32885db0c9d) (ReplayFast.packedGroup 6 0x18f441a4ff78df219ca498c02b1bf63c5485a48d9849a3fda42dc1830f5224c442d458d8bca23642c650bb849a3edc85ccfa70da53d2619f8f489f2301740968f908caf1a9c18d85890cae0d6285bc827117541d683a818291ab24e446a50b58cf6406a859c02100fd42c677c83e4a15f1dfc2b3c603029215222aec5670ab942b6354906aa157047403e50a980d20cfc7e650a7836a05aa852c6791fd5428e00e807e926715f421248e9865e3cb246cc8d9126623a2815c67b205542861968f2ca13f019c21b50458d8a411284ec6f910121d0a84dc6fb0c05237e36388dea13301b479c50978df21c627ecc8431fb21b4284acfd9108541662d19058a12721f4332889f12013ffe0358ffea12301ac2d384349feb01547fa508f8c3215ba83cc24b00961ac483c48cd8c4e2332487c937121d42360ed8d66a1171a142aa878c911f0c644478fb6909724d44255089802a0462843c031013140ee347903a924f21f43c6889f124d42160e78194a077158481d4899927a22641c050838dd619ca840c3b5061d22d63bc88b4a0ff0c5c81e507d8062025283dc6b908ea10ca83ccfb70ef21ea4498887ca0ef1ef41a345758062024a2b8c5710bd215d2833c05920cd41d642d889f11c541ce3de85aea0e317e42f985a8a0df00bc0998092a0db00bc099809490af24d442b506b862e089282ec03b20b922d645f88b50f5141a617b82ed0741419e81b902f1f6d22be4578551126e23742e25065827e060a831c1b503dd3ffe35c84711ffd418618e9011207a40be81788bea0bf073c7dd505d89a6106a82dc4d10982180a82cc59d0c05415e1548112a0ab06d401b80e4a0a724dc4579024a0a31d0c827c7ad0ce50cee0269036866b0cd419d83a0a09b1d84820504b88ce1bca498c89f126123fe49b88ff0cc922d6477892e905f20bc45a4929926a24a2824c7a700f5411e0258fb78d623eda041c6f90e390206040800101054116197823ea087008420150418df21d1a7d4c31303311eae14283a08f4f3ea445746638f56198c3d3503f8042409281dc03f207540f63598224837f1aec0df503b88fa107243ac317044a21d449a883b010140e60da803701d940de357857b08492436486887c9fef0c5c170888f1fed40d613989d8a06715840b6503184ae1164010900ca05f23bc43d502d8be61352815c021080140a633b86d28b2b1af43e486710e9916462ca85910c05409e7ca8902a04b1a142a78402a047073c0cb45b188d23e722d7c5af0be216c2810c06d1e95407e29e85aca03b1df434c8672a037154420150198d32157c7cf5017806e06d47e05015863a3fda486c89f121a1b3a809c57d14754046357900f8b121092806cfeb009a402e485900980fe21064778840a00f017404c43498d86018421a4347868e0e341a45005805e04a47e85003863209341128fa70da940063a3880d0e993ffe2cc84349ffb003c00581929ff7002c0ca4ff98496088c7d5807e9fef1aa402a82249feb04fc18b8225030621e442cc91510b13fce0338432862308240b4830d86220e141864f2d80da3cb27f8c63f0b59066e1d283a715f5065e0cd8013032d3fbe01c82149ad30f0c3148df886a30d441aa8a169acf05040b547239ace358c3aa8d688e3f1c8c334871e9fdb147430a84de9103246c44048839156220a7f5c6a70da53fa634e821c9fcf0cfc198826e8abb15743014fe5814a038a7f1c3d907ba09027f0c69d043a05740b380170196107a7efc3d706813f760a081949d2314247ee4e8f9d1a3a443a88e8e9fbb03dc3978dbc9fb73aec75b87511d713f6644f890c9faf1a547884025804a0a340fe4fd5828205c27e9c16706153f4605280e69f9f39a473587511ccd3f3636282409f970f4c79f4fc9822609fc05282a49f8f184c30a841e9f8b2504445c93311153f0e14f82a704fe03927e0c0a501c93efe0d581a501c93ef629f8788924322ec49b89209f7702940884fb984fe005a7dbc31904493ed6154874692470164212486f90de24544914fb385960e827d8c38907360a727d7c03f02d93eb636086729f571d2c41d486b80fa21ac7d4c93710793e9e3a589029f4b01f445cc8b9126a20ea7c7c0131f1d3e8e22f844516a93e8613e82ba97a331dc16e8bd09f3f11fc7cec03508393e6e33987fb0f06180a6abc025005a355a7cac93511713dde2f7860109ad3dbe02e80948eff1fec3bf4f4d8cf611442004f1d8e8e3c5e13e83a08eff1dfc3014dfd85ba19f401481fe9bf719ec22a86d2911f0d5c43a8935111d03b60a0816c81d303a400680ec9bf3372c3254df78c32101c26b4def83460f2c07e81cc9b9b19346e5c3eb02eb23dc47c88a682df05bc0078174813b00cc34d82fb04ca086a04dc09d0016026a620c03f083120a600a80130c7e0442413c0091052209a439c06b10e52336326880511273b6c47848738b4e3cea41ac3df095120ae347841684c31a4412e86f2837f0cb4130823e82b31a8c3528dca822f19f40fe4073809201340df8df1037e048c0248df3037e012402580731bd501d63a386f9054901ce03986c7037e01d408d80490096013402380451b1e3d346fd8f7f086e11ac23182b90aee37d46f78f37047a045c089815903ae003400a8dcd10560cbc1af88350b5920ae0df804900ea37d42bb81591b9a011c6c780450236)) (q (ReplayFast.packedGroup 6 0x10420e45939fb201f22c7c5930b1e180a8d8c4b90c05417e095905ea35f0aac8a251ad88c643928d5c2f902d5469e33d91a6a3531a3c23c90e4a1df00fc87750e5807643928d3c4030802183429c84b7118a17928acc25d22b1461e3479186a34b06d40958fe4a34715dc21b51a185f2086a7c9c06d1f25466616f9198a33f01ac7be519d8d1210028cdc6b92311462e356801b023a462a8ccc68703fd41fe344907ea32f127438151958d721bca8c9c2cb068946462a8915aa31f019c7be518d8d5a012c090918b85563eae03e8fab044546262368ff2a30f119c20d51858d8e08f28c1c8b900f54606099809aa2ff430404a517d8272026a8bdc12d013545e62008f150da145de01582dd03fd41ae02a906aa2eb166487651738d36086a8b8c2cb07ae0d128b7c5e70b5945b63338432a2d700cc04c5169876a3c028b3c05f013145963488218912300b4344901b05ba22dc41981fe86b70b746fe889106b5458e0178094a2c315f42218424a2bf00cc04a515d80660a828adc68903fa3c8c20151598d761a448abc23f047a086c7798218a2ab1a7410d5153871e0a8a8a8c69d043141ee030907aa29f24cc2be90b78b8222f2011c13f0142008c85b8932a29b01847be514b8066024a8a4c05b0129451e00a8170a28b1aa4127822289bf012c12790a289b313642f584de9f531d2c82b903d002a3ea288fc02b223d415e35980590e96415c11151438e2a1dd28a0c2b90d820902782c2b91e0944fe1ec8344a27b151c3c2814ca277241479784fd1e9944e616c816e9267015c4994d859b0a364a830c5810c96208c4794d85a0c2361289bc7551c4144d61658306a2671b1411e513185a63ef26c2cd851c2d44be1428672a25b1d8c34f512b8afe1ea2894c569083d3ce633687189b0b361402f8f38814f1c040538288a24f3c543664d859b0a364a892c7990ad5448e3f38e229b0b3614830c4e31c3136167058d8520c2386470b843908ea0184234906f00c2387470a8d5d0d5238748018f2f120a19ec3668755215a3882890c4ad1e99447e2a883fea23b0f6c1d0511b9eda22f2867d0370af6433a88ccf090f91445e02e8092a22b101c0b651138cee1d5c366511180ba3f72867c8bd1eda170a856c6bf086d3fe602a90ac9b2f0bf42b548af915e22aa4efc5b713bd361683086f11c3a41841378d85048610e46cb8e0b1c2e23ac6ca4d97848610e42348e0b1c2a19ec8678d958fae38926c2ce191b0a41826c6c7cb1c4536161378ff90112023c121843908e611a48888d8d1b22365c6ca86a90cf624c46c281411b5e0c4c1af90b902e2152c7b851118486382c70d8e150d52014433d893121720c4c6f38daf1b9d443e18d857f1439443630a84d4a21705840a651098cf21b4a801c0272005441e3428402a0c341846c951058ac21072830d0ed20c23862881c7ef1c35440670d857f1c4943fe1c1834aa1fb00d487dc68f083543e61658308a1ef0b340a650f584c6017c04b4f339e66384a879c56d11a317e426b48b191a222c2878c2630de51b5e20d84190d3215ba36ac6d70cbe1b52877c5691ddd43b60308430a1ab018449b50c98c82076285dc49f016137a618b83191bd120b6416887aa0ff12bc20050798fca15ca830c4e31c2d404e08f8d5ca01b19ec3685003895e3d327fcce1709c6364a7c4c69508351f6637587d90fca1e2433940c38186005a799ce1d049a382a782c6c1047924f6189819692731b1c21a49378d7210d249ac6a9200524b60258ff8925711348064875849621d2427c3ad109d246e35490ba922b112c809490180c63e2247cc0631e6523de03490c891df0c6483c48eb80b24182473c05920fd239630c8f04835f06840d741cd834607320d8c1a1036106ce0d081b28397068c0e541c983460722403c7f7100d200e3fb880290031fdc40048058fee2012455c45521a9214e4558852913f23e447b4831913e20c244bc89f112d210e44f8842905b23bc41648e191de238245fc8ef117d2136477884c918b246c462485192362142411c93910450e0649c8380918724e4461489b927a226a469c9151259234649588d0908f24dc4234009926a0022332c9010cc9179647585e4913723942f2482391ce179229dc8d30a750e0644d83808013208c004482d905a0022418c831001143ae338871aa1d31afc21750e780ba41ba81ec05920790cee225833a9f7b1fec7de40258d0600926abc0291aad37be3198dee9bfb094c6fe4f8180d63e027bdc06b1ef5098635d82608cc30194330414d835205323c4c7fb0f1107060d281c08e071ff438141d9834e07627a4c0691e9142463619090837f01a40df4f3780da3cda872c4c90835438e1ca838f0685438629e85a8a1bf1d3c3a14f85825a3e12498c4551261437612f90a0a1731aa485c8224854f0bcc1d042a185420e1c15350db8f7a1fca476c469086522762f28381113a23b285ac4552169436601a84690131435e0308432a1ab00ac85a50d380c2434635f8432a19f1a9485c9014a19b11cc2cb8348867b0cf40e88192a0bb1a5482e4ef387ae3bca44ec8f9113943260a090c8a197017c12f904490fb227c43e50ad849a42b2864c33f0331431e24f84da864f0c9c1d050c5804e02ec200485b8ef2162418e885aa187024c860c00d02253e9e7d386d0a17f00d423f9006a17b) (ReplayFast.packedGroup 6 0x312c3418b4d08ae00640028b7907360e243b7892d007a0a745ff868900e620f47978401094a1c7a496c0050ede1a0461e87eb18961a0c5a6845718ae00643458b7907360e442f785fd1776010c2b6855100e620f479791d1223e197c252897504ce09741028c3918260af438e892d130619b41558c4323122e724bac1a514e22b7405c846d12ea310c098897d89de2e72341c7eb18961a0461e80050d162de41cd83890bde17f40198031053a2eec2b685510d061dbc243897d0d7643c24becc57073606941c88c13057a498c5ce82ab158a2bdc53c808b016e25f2341c681187a1fac6258031177615442fe85ef0ada00cc5bc8c471eee12bc3418ae6930701640d581a70882462c935468397fe2eec1cd838907220e5c0d581a70116098c13582bd18720c1c08782dd173a047c4c14681800a2de41cd8389008200d401f829d17fe2d345dd86810fd61a0a49bc7610df21f6437948df988e138c5ce486d8356069c08d811d021e2e72424c31915911a0e01a8b4d00822ffc341876f098e1c7a341cc4b0032311c091845d010220f47c387df0fda316c8cc8c388d0317dc2fe824304a2091c61c8c13208a06fc35d823f18be2f6c18980490fe2312c2d6857f20ca216445e833b1886119c49b400587360e24151926518a62de43408c3d008200d45ff8b4d148a001412a8251189e1fc461c400587120e6c151926518a62de43408c3d148a01045ff828d006a2d3400c802510da21c442488410fd6313c3418c470962048c22f80c1000a01f2341cc4f17fe00944388841169a11dc34180791886113446f40799ef63fcc03c4683989e2ffc0128f87120a1a0c5a686a1220e1134621928518ae49ce3a886cea20f2ffc46f8b4c80f32f6c5ce811d00f1291601a8b4d1896291421c844b08c24a1a522c035169a312c0208bff051a00642fb85fd11be090c12a8251048e313c61c8c13208a06fc62f85ad24f22f6a46fd10700491a065bc8c5324ca18042f785fd07f21a0425984dd24e60a345ff803d1776237c625856d0aa2291246fc033169a006446f843908b21104943d287189d237e20088b7108606944d480b700f6013402580491886304c46f8bdaa4e717bc30083f909ba2de4629838907360a8c93952879efa310a942c46b21a101e60248078a50710e40405281834a069c09c927f8cb207c293ec43908be3ca464f527b8356069c15c8118a4f315fc4f95277865a3ff284ad09500f949d60249064a4c706ac0d39262a4e712cc4f752718d7608f2937c597068949b60d581a7023149ae08c8b9ca4d306ac0d381191e260aa408d8faaa4cf0f0c1f45265835206ac00b5263825e043a930c11b1e2542de2bd90b7206d4726363806d2391497e115822d086d497605e81b0a4b71c2c3888672918b13e430480bd0362231491152598d2a1a4c2b548a58c7e1ef40c785ac863f0efc18f83e91116229292bc7fd0dfe180a92ac1690f3215c2929c51f08161252928c187031a005a161c3050585493e14182c0a4471824911524d892a123435c8436a497182c91c52498c1648e4795864aa48f141c31292458c1648e4795864ca487049c429c85311f5490634c90ef083a48fe06e81c0a47b17e42f985aca477218c3255239875a02dc0d852378a66136291acea11a7e110475440838eca020a919c229057d480e1c383830456480a161c69b04390afe161838f057d48c61148346a45f08a487182bca45b1b1411d522b8a8a0532914c0650471221e1e7863510090ab6156888709e9489e3c18548a44b0cb40348f449f8b1e148ec48079f8a201a7adc0ef1eb5085e34b8216910b2214156427b84f60a3a911c499096d245e1e2872b0c62245a910c2331fbd487e389870d0ce548761e28802a40318c4900521581a2485290dc27d07be0b0290cc633079e48021f3c35507cd485e3968804a42b031400b521385960c2a908c5f309b5483e34a841ca41b17e426d44b5893212d2905c6990835482639e83df057a019416052079db62012902c2471c65480e08382baa4031cac40251ff8d2e086a8fec53d0b5547ee24c84f4a3f3019400b51f78e2a03641514917922e20128facf5909e9446635e9118a3e70f3c4018edd039947c6361842ea3df1cd44024943900a250c27a51ed872a0a7a8f5c7a3100547a608482c0910f221c46748c5918a21828f3c6c321ad479614e82810e31478e0bb879f0689478611482ba92a301ac21848b98096112c359807f117210924a5c95101fa252a8efc69123bb00cc10c50d588ea4352825c68f20953bae0318eeaa3b71acc11151d982860b5a8e9d1d3043945060329140a113073c031908903394216031908482e70ee40b9510790e22104039c07300fd42d6052812b02253ca603390d08ed31da437947a7803a428c3d390b48bcb1554883449b9e5e012c010867b104e100c200849b0c1a13d479485e4a3af1a7423b90e49e0b019478251d58d5237ea8e9c0e102dd474600e84572035473e01c82189fb31a747ec51cd84ba086a8e5c7810741472634e804122ad471e034832d047d471601e869b060a086a8e1c4f914bd470601d8418a20b119488251bf8b4a10da8dec69d0082107a8ddc46b0865164e353844d003e19f42c951b98e020a22855c01b008e42aa8dbc14105f205c28dac259214101ce0398080a367166423289389fb3))) (q (q (ReplayFast.packedGroup 6 0x7c27a5c36106152dce00f801b16e50b0e01e82c299c701347d2833a94f70e6c1c881ab034e04647b28ff28efb1a543be4593809a164a4bac7630d7a4272459c03f1acd1df6263808280e7006c0394405880a1b0435e8c34880b338c3628c2e816f013421240798df23eb2002c00516f210146278079016e30e44598b4d0036095c2308073107a21047978f87121625d461e867b204a37ec5738c5b0d421a8c62f86930efa3fdc62b4975835206ac4ba8016916710146278079016e30e400288b314f649926fec1390cba07c257bc139012929ee01a8033006230f45ff8bbb04a62242459c45514f637f22e0c24917fd02de03c8405189e06a40d385c103260c4c19683311826317c9328af711662be485c8ae7009624145a68f2f016d365e0d481a50bde17f40b68d9702d517062e092649bfb10e422a845b163330f46238a458d2a29c22e0c079080a313c5bc85c11826291457bc46108aa2d3453dc0351879291645986a915f22de43698019120a242c7978841016e01cc5a648b38492093c5ff8033169917065ed8c4f148a00d401890cb016e30f45dd8c5f116611542a8857f0b8129165228c430d8e313c00c8bdb0b6a17dc2fe8b4d08c229ec61e8af70b5a10da57bd045048601cc41e8f2f204a1f4462d4a7b8092118457c8019008200fc5ff8bbb04aa428c41e88411f0e242c0ff82e518b62b9c3e58c5e948b00645ed85b5189e06942fb85fd08421a9c224857d1266015c2d588bb11823cbc42180b7169a24544d5807b0922102c0cec0b9148d02de01a8031187a22ac5dd4079880a313c5bc81a71896499403c80b718861a9c0ce8b4d006a00cc61e8bff087e094c12492811872304c62390cb200649dc62f88ad17b63e5402b900e833b090c12b844d049e30e4609904518be013400c81a715ba49dc5ed9183202102de03c92650032312c2028c4f16f2067405b8b4c833b01e49328c4b080a313c019847317fe09247a58c12816f090c0d481ab04aa095c1278bff1872304c7cc8a7b0d8e30f422c91bb188e400c091904880f31014627926515f202dc00c8c4b16f200141cd8389033a10e457b8b4d08b2117c2268c3d188e310c02084c7053a2ffc20b8a4503fe21c442080790cda1dc438e4af7806a30f42289281188d26160d481a70b3206520ced26518962de430085ef033a00d49408c3d188e135c25789db011e28da0cec405189e499457c801918962de45a6819d1632261457b8c3896332b7403e4af98cf619f461e804117fd2bde57b87dd18bd2bde420890b15cf1a943694a0d841a0a724c2c841121620f47c38f2f12ea30f433d9003188e1b4c35186a718ae4a146214975808200fc5ff8dfd177506760d481a7009a012c0248c4318262f6c36391b31ef616640ce833f187a311c62f84af1ea102de9328019189610146278b79000a0e6c1c481a70cea199c34a86970d2630f414e8bff18b6283405b8b4d008611644c2854b080622dc4218833233230e456e807d009601244ba4add834a069c08d812324fe311a53dc04d009601246218c1321422f6a4c2cc4f169a11645ff81a5130a29ec438913903fd29ee0d288411f1641fc2008c4714f601f4026804918863dec5ed4a7ba18a02e45374985969a2ffc0d281a704ee09c4912816f17b60b641b4804903fe21c4420807d023607ba05bcc5b17fe30f41c481a50bde0e5c2fe8031177615cc187855505ca2b3453d8af9011602dc4c24a0d97fe30f462d83890bde0e5c2fe8255169a00c45dd8573061e15541728a0c958b1a5423b8a71898e106a522c5610abe2eec1728c5a90db196c1fb81f2880b06a40d58405002d1aae125807e8d071a2c340c76d0e3510160028b7907360e4400c8681187a10141218683169a1fac62584570d56291435a86bb0d721adc60982bd1886317c025886d23060cea522cb4d187a312c22b8a450ede1a2c379846d0e32310c37c804d14e229e4930807a94f3115c41e883b1e5e3e5481f833b18b61f3462f4a458ede1a2c1cb85fd148a1bcc236852118863c4c53886f90e8619cc3d6c7ad0fbe1e22538cb9d09de315a522c39b07221ad435d86b918ae0af4621926d12f91aae3408c3d0d062d343f58c4b08ae0064002868b1eee29143558761212d1aae6258c3d0d160e5c2fe8c570fbe1f4c62d878918be1a1481287790ce61aac45686f511f9291635c8a4511bf237c6214a4587360e440d581a70d6a1aec15e81188d0710141218681000a1a0c4c1c7eb189524b633687208d0730f4019803117760e241cd829d16f206942f785fd0b6a15442b68683188e3ddc257844f13de2a0458c80b7011a264a341c5b50d1617dc2fe876f090e1bcc35c86b71886317c2d4843d0af62c72202c681187a0064002868b0c020e6c1c485ef0fd6312c34187610df21ad44968b4d006600c414e8bff17761c743448551094a135c2028487116e1bcc419826b22ee30e2496c6830d6a001434586f90ce61d843f58c4b0d0230f400c8b7908ae24b47bf8c4300e6013422b883d10763cbc7ca903f206e316c3be8c5e925b01c46258c3d16f217bc2fe8c471eee12bc522871d1776010c2b682050aa22b9a341c7eb18961a0461e801916f21a0c5a68457125a311c2578a451776260c88f4a4588ae006401e8bff20fe260e45b884300e525d65ed9225182524b63408c3d0fd6) (ReplayFast.packedGroup 6 0x14022800b033a008c627844d046201a4276801b00fa20f441d8841108e3e544858b9d000a01a462986970016067405084e309de164c5f38bf30df21b043b287470456086414580c1094a1c622c9c6a7008a087c6299011126610142c9893d109633243be8cce927b087c20286a70046314c63f8cb7197e1be480e91091975212e10f84050016314c5628c8d19261df63b2909c8b27008c33d8fea89db1a9c226802318a6067c59b8b6b16e2164c41e883b1e5e3e54212893309d213b42718b89170a2b147b291a71701164e4ff926316f908c6118823b80362de2118c44d0d4e0014022819d004601f441d8f95084a15dc3a5807100de069c609893d207905ee33d840081071d14002839b07224614621808305520aec0348c4f16e606740028045004601f441d8f950d4e1094425883d173a2de45ed80a1104e05ec07f4083800a020c0388271046206743a28c4f2116008c62986f90e8e1d3c3b285931f4a3862041c745211601c43a2823b16e63ec40028045033a008c62986f90eca1df48c28c4f187a01f433d883d1e5e10043a384a50cce020a11dc02304751d160028071004601b4033874504e208ec002806d0e8a0e44033839b0576002c0118c53184a460c8928c12a307118c522512598ae2dcc0028045033a1ab443d884100fa43c6627845918791ab6356822320a30aac5ce474587220014033839b00da0aec022802318a61d146128f9918ae30f46098b9d189e2de422c918a9f33118c5504c258df21afc3b2874693ff01f485589fe8e8b0e440028067073601b415d806b0046314c6098b9d189e2de45ed8c470d52006c22f918d2156315c41e883b10821be435f8f2f0e96242c8019015187a317c80e8c5b0cf21b443a788090e892a862638f8c847704ec878402398a6090c11d8023220e309448a800500da08ec01191070486309448a800500ca1a5c00587e704360bec1cb85fd18862e7427784e318ae311c37c86c11f5a1d945504c25989e09545ff402380462d323f3cc4f04ae30e211dc68b04761adc3f386f90ec241423f3cc570046090c6128915169a1fb40028f9900da310c032897c847708ec0118243184a24545a6800500d201ac0318f990fce422e62b8b9d09de310a11dc23b00462d3435d87ed1f3108ee3f682430d16309448a80050016086c0118b4d07360e441cb85fd068a3e64032823b05821be433987910f113e66609824b1871245601c8914984b008c5a68bff04a22f2e3f68c38976f00fc819482f905e422a50ecbcb1961245634b829b0431008e121802300ba439c0024023984a245412180232502122404d81331765008e0118243143a026c7cc8c38943b06940d4803102d605b42f785fd090244924c3c0871831245661287eb0b82008c61c8915090211d44c381ab0352017c00b49878bee17f42d5802307220e5c1a08bdb176e0c5c6258c430afa287248ac2430046170461c8f9921ea025c02d806118262f6c2fb85fd0b56008c1cb839106820e6c18b82bb1896310c5ce857d122a261a7ccc5f707220e5c2fe81390266001402f8061068216ac6218c4b17b630862be8a1d14760c5c2218c20984b313c0118243184a304c1268c38984b017c6124d97899a3efa643c1290009008e0118c8700ba2f6a643c243184b41bc0024bcb9f32327a011c0230b83002c017800480472f2c01185c10486024c60cc1330009170602d805f00c217043f38c0b988e460c5ce45c1989e17046094bcb8046090c34b8bcb0431302635e874697970a6c5d9c00500b6018446f4023827229c40bb82430bee17bc2fe809b012610e4242848708de011402d805f0b56365c2b68bb717661a5c10c829b0046321c5e58c9f24ee330a011c6a9173a2de46258c4300462eea5d9c5fd0bde15b42fb81770b562ecc60c8c0924ee302c1248cc29813327c1248c08983330141248c8697672f2c1248bb2976f17f42f7856d0bee05dc2d58c25183a30645db92778afa1544527489da4ee445a0e3c03102d907160e281c7113949e6072819ca4db0aa43a58222a4d706a40d5806d002d21b60d281a710d921ae344802d10d607f2931c257010101ee21c807aa4c318d40e65225888e49f28e8c677049e1b428ddc065023146ce3668f15200530be6518bf3185e22e466451ab988e13846214bf982fe1e8c5fc51899dc60fa28c2cc4f089a310a8c1c4e509c6328a89cc06d2309447e82285aca06706a40d29032a20f304c1278c4ea1e306744a647e78d6a1f9a49bc68b072e17f435a8936a18b04c408a4add898e0a8a550d09d0f112a660d281a713fe22e493f8b88917315f445c49ff8352069400e8b7323562db20cec005073617dc1c885fd034e2de40ce8b9d023a047c5a68c4700ba017c030928117b60aec6218c4b0b5615f44ff80f7153127fe07989fe922b304c5ed8391072e069c61c8341062e2a840798b00833b016c0338063169a048c6238bdb1886046c0d285f70bfa069c0f88add189616ac2be8915135614740ce509780662bda83fc5ad21d9320e32e853498f731ec83f843f08aa326a63dcc7b190e1124641507fa0fe327a538c695006a11ec538507f887a330a824c3f703dd403e222845118f53fde2348f289f4b138c5cc4f998876321a3f3c68b072e17f437c86730fce1f6c3c44f7782ea3b427b2c01b00422e027a8c1a5034e)) (q (ReplayFast.packedGroup 6 0x2ffc34481fc894f067c16d91aa82fb006c0be8b7883fb100479181fc8937317c24d8121173a01940318c1311d62f6a24dc04d00fa20ec2718f95173a018c3b2440581061fac0cf8c4718a6071416d8c4305c6020c038802318961234202819d16f2006c2708ce318ae317c241c7610d6a4272202cc53038a0b6c62182e3009a020c01181a5035605f426980eb1f7e0a2c14d811b17fe01f4671883d18be3e1c0fe86870f9a316a0cfcc53038a0b6c62182e3009a020c01181a50356101461e849b0906067c6258021188601340ce84a68937314c04181c5080a30f4010876f05b6310c171804d00460e6c1c881a709361294266819d00fa12ac41e8c4b1e5e24dc8ce8c5717fe13bc1308b9d057a431224dcc53038a0b6c62182e30106101461e8023034a06ac24d8c4b0956046c93c44ab80420134253ca7900f9126e3b786590a59101623c8a4485c710e4220844716310b6e0e28c5305b60b8c625845d08ae311c8c18c3c85c71fac04142db85b6019c5ce8391038a49ac1cd82bb1826012c04186b90046314c2028b7923160b8a202c2db07220714935839b00ce0aec609804b01061ae4629802302fa01fc41d874b0d5a0b8e8268c5685b749940e2c0830016001401d8c3d038a115c4c141c58016001401b8bbb00722ffc01d8c3d0032020c01182db18861fb461c8891038a312c0248fff17b50b6e0058005006e2eec01c8bff007630f400c8083004601345e581c5838a4024438423b82563eea118c71901be1c6a0e2c68922ed028e4a981571291020e6298083014610e482e90f08147028c62741538072005a051c08300e2314c0d281ab0476028c0a980190042007c00e926b046213b407581c5053638620a9c0830476028c0a98c53187a311c0e2c6952359054e05180830046314c0d281ab02a6002c0228c47033f13346cb80eb02360a2c14d819e82a7054c051823b038a008c629839b0722304c623804b0d52309493482ba838b054c051823b010601c4011839b07220af46098c4718ae012c932803700722eec13887a7189611ac53d90511585067e4358bfe82a7028c11d808324d600e40a9819f023601b4038839b034a0e440d38f13058244e479b827706c607ba0cfd26b007200dc036927b1776311c08d802318a60694266928501d20a2c0cf80470f4e312a0cfcb9923222ea20a9c083047649ac01b8bbb004608ec041867b0146020441e8f2f1f0e100c455926b007219ec0d28bff188e312c0ff846b02ae269a051c0830476160c202800b0076126c01c80370046067c0d281a716722ffc61e8af91776164c5ce804700fa1e9c41e8c4b1e5e3e1c7a6840303fe261425384ab0a9a0b8c16d815702a62f6c4ce8827014607122c9c12b034e3eea24dc1a7023604847dd8b9c880b020c2c18593080a008c3be8744880b314c0d281ab0236038c2028f2309351d163a2807c8efb314c41e8f2f09351d160d481ab008a005a2c9c23b24d6160c0418023034a06ac0758fbf0516046c2c9811710e2210403e804b008e04ac5cd459398a606ac0d280eb05362ffa2c1c08302fa314a276cc0517821a5c48a829b043a0be413a423b8106008c62981a50356310c026823b02fa01f441e88411e5e3e1c4858405093603ac57c8fea8937129426684d3188e3d3461e44058046314c145829b022e2ffa0bec1a5035605f211dc04d18a606940d5811b0476006401080e509a630f211dc11b0046314c0d281ab047603946cb80e3094a134c623828b053630f47a68bff116e20cc08b423b82361a9c59c80b30046067c0d2803b00722be461e8bff047603a4145811710d221c47ca8f8b084a100424c862b09fa469a11dc03b187a1a9c0118c53099a311c89d8509201908c626684d318fd05f600c8021003e30f45ff84d3053603aa060c4d3091d020e002808300ca304c04180c10e8a4614627823b0d5200140318045001606740118c5300fa20ec420874b121645140be8c4317b622e48d5872f18962b148068c3c82fb001402280230d520674032806317e630bc43a886d18e503063a29185010608c462986f9000a018c0328745008a0674011859301822e0c60e8be3003601f441d874b228a40541548c09194d0306011819d000a01143a2808300ca018c62986f9046213b42c9800b0d4e05f45b88b75018221d46048b7d020e2a620bec0ef0046069c00d807d107a20ec3a58f9502fa2f5c8a282a9218905f635384250c5613dc62986f90e4a008c0cf90111266160c2029145207a0aa40be8c09167e333c24d8ac5192510163928c53080a427461a4593993e2e346148bed00361acc475807d19b220ec9368c0889db08c462986f9000a020c03180650e8a008c27685930efa327c6148bed11d6302466c477d8e8a020c276800500c60114005819d00461df443d8841117e01f47b2801b003a2e0c5b88b6d20661a9c4998b888efb008c3a28083046213b42c98c530df20014031806518121df460e8be3202a329a3bec0050106018c0328045033a008c060801b00fa20ec7ca876597b6404462f4593800a019402282a90eca327c60e859322891d960028045033a1d945c68c2900361acc7d54765800a01142c991451825164e0028045033a21ec420823b00f913b69128cb1089a325a118c76318a503065c68b7116ea2e5422688ea81071d1462180830e8a) (q (ReplayFast.packedGroup 6 0x4616018830ca3073b7444350fd87be43f28bbc3dd1de12eee3898bbaa2c3036c14e515b8f7a063c1a24c538c36314a8a8d22d1e6e08e403485aea2530b2c7918ef30ff644a2437c86f0f193d3e32083e11e9d45361668141060d45163e384a8a27f096c15d513b8c62200a894c2cb1de60f5c3fe8c04a24b2cfc18651058d7a1f225f6c3b517da0c1a87ec7410e7e3d92878c79704160c32864c71505413f961ef8741057a1b1462b4f4f9e9e3f9462b50c58c6247ba85ec229068542e676e81caa13b29e48f181caa11717a42fc84dc9eb7221c7ad9260a0d7179c90850518ffa0a041d04f23876a083c4c2c797061122a64c288a89df7038479148659df62192827c3cb03991d76365875ca09b06a41668ef0a0971ba43cb87f29fbf04347ef503f82c648fa440c065022521864408860a067147c8a1502f80d208f280dc61f0c05405e0ae8163002d404677c83eaa01f101c26c5009967e15c27e9c3b71fa53b8e77181cc9fff1be414f4fe9876a0e54177829c9e9f42a47a780650e893f968a08f4f00d2076252bc4091919271e52b817f138d3f861ca838706113f7e08580169f7f124c26384909f6b0b3c3c4482f905e17927d8c30906163eae01e82189f4f1ed485e4fa5859a005a7b2cef1059e19ca7a5c619080e30842b54f238c3a0702789c22b021a0afa6cbc2bd19920b02671c03b0929336689783a0999f00e47f24cc980ca08fa65fc2cf074131ce1da8c72996f3f2465b8067092532ee88b8744996f016c7e44ca38076107a64fc0150331324e02d8744991b12542458061086d321e02f823898ff03d431981cc98f708341504c73853e316e17583a098af19041f084a898a7059c0e04c4f8e8219ca623c2eb0549049e05d812698870a048cb4c0b8baa302a61ec3b901c20a8a61ac73f232d30be1dc80e11e0130a641b83ea984b05fc31781ca984317e426a4c1d876a059c07081c0983317540b38c0a9827082c13b4c0b880e15c2602c67317ae08d41a14bf3841619ca5f6c39505492f5e3d887bb0ce52f2e165913e9783080c13b4bbb876a083c5d9c27d053d2ea639c873b0ce52e8e01b91d2919b1fdc466459388c2164a24dc6b309352e7635491d0918b0eb446246ab80961aaa457c455115d2e6e01f8fe094f71e6453d49878d32261a5ccc3cd242d25f630d897c943b19e457342db8d0e0b6a276c4ed1439227612f889c972b13e49114b8d8c6a47ca5c5c24d23a9137e23084de9713015c8b04b85809646ba5c1c02d22b500ae015901a97030eb43084a798c6a29e24ffc3c913fd2df602c91da96f31ae48254b7588ae40fa2f2c02b0bc92dce35f91be96e300fc8824b6d8d2247325b5c05720211cde34b873687670bcc1d945838d32160a59fc04122a12ce613491de966f120487e493980da24e258cc0411fd1224e90c88931da12be6304850d0c991846308925c953305940e04a7b8596059c7a54a79879e200a522c2291fbd27fe31691ea931b1ec43dd925a930f105c30e9240930b18d47708edb03960c6c401477d8c221df221ac6c30b3a10d24c1c6270c9525f60b389538f3215ba49ec93d0ce61fec1678ef0927b08b439d8f0c926f0ed40d280d51de617b40e048df97162e2430148b9871e0e0c14f487b86a60fb243ac6290fee193446688f10e4a3b847e580ef039921b6325886b9126200a425c3d723c1211e0ba864c90670e541c28203053d1ece15e82c1014a47e23d6c03f0aba483a3d3c64303e91df605c81b08ecb1ecc827474587c2432239bc03905360872356c4bf099e180a1bcc0210cf624aa191c12b202d0c86191837906411a2637b87368b83012c8a245938cf6449c81f4583807e44a22a6c4812299129e02e8dae893724cc817906a890706a40d58152880b1be41c8c6bf0e850b6e17281fe83fb002c21941c5880e12520cfcfa70445067618b90b882fb131c38c408381062d340ce817d00b6321a0bec405189606740cf8c1900c204e46238c530886116c5d18c9f02fa1394651419f833a008c60c8087010a27620cec5c118a6067c21c819d038a00120cec19f087217040118c53011225340ce81c59f7e134c0fe419f880a314c2fb85fd033e00140ce806100ba16ac0e28c4f18862f6c62582db0afa263216dcc7b14e2311c222845b193507160cf800518a605f403081c4833f17042028c5305b641740cf926500c2016c0fe8c7b0d6a302a0fecc53093607f20cfcc530b8241740cf80950b82314c24d840500c231ec0fe419f8b823efc62981ab034a038c38b819f05b610142fb8391072e17f487a86f304d6435c241805d0b560d046218bdb1872308462544838b820252202c4050906018423984a68957036438c4483880a120c25584a689db403c64b843f18fd12ae940805b11bd129e83680048907101423f84850b82120c4c384a6893706940d5849a894f314c0d281ab1766126e14d80e289072ecc21c813303fb2ffc61e802d03f910160418b4c85c71acc02c874b1f6a088a16dc1351b2d07166218c5700b625f20cfc1a50356038c38a80e482fb1a2c37c87610d6a19cc3a183970bfa1eb2041c1c50106008c62982db18860b8c0cf8c4702fa129c62b8405000a120c24d440598a6020c202817d038a0b6c62182e30046417461e81fd023612ac4c141fd8046314c0d281ab01ca038c252828b0536) (ReplayFast.packedGroup 6 0x2cfc2b683050ad5043e006800b021d4e0e1da830aa703182c3038a84a6ff0e0c254537d90be06c29bdc85f17014de67538eb7089a34f2651c695194548ee018830e8f830f6c3e0932c94ef0ea41d38a76a23b018401980969dc718a491d81ca9c830f0c7714c5b85ea316a713c7f90596447268bc1cf029934467138d110492095468b4d119a22093c7074e279c4e35241238e40a6ef1a8c3685375872a0e1c1874e33a6ea38a471982571a254dd69ba8d23049a34629bac24f0496392a9b9c64303ed488e031806524452aa63048aa8a6e30edc0d2936f9f4a0e829b6c89f0c99218e31483c3039b193443181cca6d746240e64b2b8c12181c595536981aa07d29b3c1c1002e17a40a64c9f8022327a7adcedb1dc209f41eb8f5aa5e31e3c9784fef97023be4949427b817a1c1c13d4337834e0cdc0ec4a1f967e085c7f784d8938f271c50f53658d163c429b1c661066947ae02d91eb01294d861b3822921c6212a9adc6970439368e2be8da2866f0cdc1d04ee5874a3b92878c36d21e145861029160866f0cdc9ad535f805e3f0293cc00d24f14d7600a8013021d4d6e0a387858f0a0b5a77dc3b91df52a6630d83b901b62a627acc2491a7d13f67ac84fca6b318fc80f52fb87ae4bea9abc5750062004c0b85355807a0a72522c2d114894d4e0e782c4a6a31e749a7c7af0a8616a29a6c545029a0e643014f9b8d863e6a9a5c71518794d26333869725114d1e2d985d8a68b00e40e04a4586ce29128a3c00d228d4d0e06d81c0a6831dfc3ce533f86ce0d0a99ec49d26654cee0a48602a667186426e933309b54ce634b8718a66f00540098112a62f1ed498b53358f6e12a2604d25718114cce2038532a663186430184c10ae54cbe3c3854505ad4cb61698342a65708a41eb8f0c928f0f144a348078a8e1e22192c3c9100e0c92994c7d526510c7e164831ea6531f843c4431f869e0c7a993c3a91dad4c963fd82d507414c8e00a80e4a6433b8476d8f5a838b17540e242e785920d3c1734907920e1c2227ec49909fa13d298fc20501be0a8298ec11303b14c6e01780e4a6330b441a253178b96407a980d301114145161ed9144a62b1ae433952798016044a308c3d924f109ee13d88610c214ab61ca92aca6271bc413a531190960e5452251b9856646e2987c22921c648c40e7884aa61b0a7497ec69725f94c2e11982baa61309f4780829f260f00e4982c69104354c0e3c78fbca6033b8493052ff84aa392a97ec03304354bee7708edb213a0e547ad500f8a3e403a97cd2c50bf237da97bc7950f1e313a41ac3ab0c1e055c0d7475d906a1fcc392875c9eb70f3c7ad4c25878e309297ac7251b2d3bd642f81ae87cb01048aa42e787ca3bd417352f3801e004c04952f18f2a19ca977c03922e54bb601c8037060d4bae1e29200989f1cfc62752e98d821d0a973c3a7051d4b96005816ca5c736e46bc811d1a794b860769290a5bf0c2c01e8308a5bb00c413651cf836a473a96dc0110016039a31ac635079e072a930c3cf24c13cf620981691e794b6630c84dd0bf215ca96bc03509b14b569488033060d4b4e2f881d8a5a3109c24952cf8506032c85d52cd81ce0702965c6910d1a0c32964c72501de0afa963c5c90a7a4b162038f3ca443062c91052c38d261c6a960c21306194afe3b584d6928f251c40252ad90124ab295ec69718a94aee1db8c5302ce473a95cc2c1057a01947dd52b784aa3462948c3072522086295acf0704314ace34b871aa56308b415f52af85961e5c3c88c048f571ff43d552ad85620d0a955c53d0b921864203856a90cb03d4284886518fd4aa6336871aa54f13dc3ba52a58316061400b52a3a53a01a415d4c7f878e31fa950c619250932fe3fd8cbea53f00dc01c830ca53b0b0415d929b8d8208fa7cbc6191f2d46e605591b899fb3f0c017801101c533b66768cfd023a04846b152999926025281fc61d076e40fa94bc5751f86070294ac5450c054a4e1d383eaa2b70f648ad4fd38f323f4a946c7990c364a328e7d291239e0c1a84ec635079e3b8476d909ca5230c1c34d830aa51f01ac0cc4bf382ce3f4c18682cf17e54a360b39284a5170c2434b8fb0a51309bc13b805f04814a1e1058308a50b172c774528180b6024a93fc63f03b149f63db8344a4f7186426a52798c7e063c0ec527784a638ca934c5fb0bda15b2902c779105d250e4a18e1d240a348a4a1d269049e095470549118c62250a483c911120d49b602d805f0575485e1da82eb242d49a668782491a25498e1da820d22c147461da820d23a149762ba8031002605b2920c5430f5e1e447da523f8fae315a85cc3cf0c6a42e4443522d890e026a3f3c7e71699489621f8d36a3070f3c8c1522385960d02649c05d1925485e14983a09f8700bc0494d538e323f0a67eccfd1aa6048c6d25211969e30ec12b8c5099db33f4676811f1a3d47e602e8192a3e730ec60a824b169d47be1ca829c983b186c60e51eb801a043a8f1c5490c054786433894514f118be31783cf13fe05fc85c51df85de0e82861c05b2185476e16587b70685475602e8198a3a7222c19051d1805e0a728c1c27d05763c340778725230649828e6c05d00b607628dfc05d222e003c0cc51af846a0af28d5c2c105761b048d3c05f047d467621c86d2a32309dc137918d80be3f328c5d07d0619))))) (q (q (q (ReplayFast.packedGroup 6 0x514464e8fd918ce307c5f28ca90afe3fd45e285690fe501565e38fd5087217d42fd805520fd028622a845b190101565e38ff71faa099412d902500c210e401987fd073a17fc1c987f9073217ec8368095025a0aec0588017027a05345b880550b2a2e8202ac45117d2308c6358b87174e01547fc8027014220b25d0cc81174213946474b718d3a2dc2812c0611faa10e484b4bc79faa10e45e390250b322542884cc3f08aa3132812cc4d1faa10e40198ff708b650b46244bc79fee3f54132825b0066090c5e390252212327422d8c98a04b00cc7ea843928592f1e21c8033288a40947ec8f6f0b3615845e3502588724092a22c43900660e4c1cc94550686129ca2b8f6f178e4096a168f719ee211142288c7c9ee3326421f8c80978f511c21c8033073a0e2c1cc869d1fb2106c80c854b0616087406c82a30e0a29c4622844519824094a228f7118462f1c65e83190ef208941708926a8af10e40199451193a116ca168c98a8ab1f546229451889231328bad175087e11246425175993a115463e510988721124222942d1959433687282a2a04b19dc33c9441197a29c466f4ff784d231427eac26918a25144132825b048608827dbc5d10b513dc661180591931165635f874c84431d2c1c98399182a30ec3548ff917ba44244828f2f0b2a0d0c63083191f6e40f41108051188a2e7c7b8847322e93dc63fc8c4d1ee230fc2348ff716263ea639a8c589ee3000401989311ee240945de854b18ba0c147ea45958e9630ec88489051e5e3fe45ee8f950ffa17fc1cf85f50bda3ea46268595188a1b0c8488f9b289611bc34b869b187e312462a944918b9165661d8ff917ba1fe45be903d12460aa418985770b2a31642778f91173d3ea63a587f9219a166c6228b7d207a0aa4189859518b213bc2708b9f189204bc7d4545184ca096c13482431206314460a8c3b22131aa48848c5d28a23184a2a87cf18995156354910918ba1ff45c58c3f0daa40a480e8c550d7a29c4a29cc590eaa3122a28c6a92212317436a86d3205219ec62a8c3f289640645388c4d1892419ca27c755188a513635f8c58a8971ff43fd869d0ce5512633f854f095a0ff2a23c6a70d52307aa22cc7114e231aaa21cca1191211045b054418cf619e4648543f9fb214748de543d8cf610fc7f5543b8af61abc3d451d985de4762a1cc6a90da550de170882e91a318644688572833f1aa40cf54358e5a2332a19c3c30c52373287ec7f921f950c607a850710c54bbe17d92eea017008412b86a720164032a17c3b51de241443a3508780ba421a2d1c5a323e150b602e8af6a857035c26c5429893a136a491c6b31245509e1548b7ca0234044767542580c202629b6c62726da4872a11c1e1139150862fc85eb0ad5507e31b91fca83b50744c7850b1329507628a850f1635506e5288a5f0b7628faa0cc13309b121ae313886aa82f18642b554158a2614644c552e580264b9292cc61703813ba630985c71dd1311e1da8395188d426e92c87190ffa426a980d30107d9504e3ad891911e950463058948a81f1ae4217540d81fa47d22e7c5cf03e14f8e1d581aea61f019493851dba7c611642268e5486c70d8c98750c586c2476a60cc799183130d61428c3496e70f348624a7b876e29ea16dc02905b5201e16a8806873701ac5b943898736020c3828389054521d61e788749f53018c7d447d98dbe1f6242dc05910b5502e1db90171f4a0c3aa04ca270b7628aa858c3a921614c960d49324950f06c454352078c4e481c325540793ba16ec4ec5405a7764de4a01cd3308a23522a00c3ad03614ffe109869ea7fb004400580eaa16342c40d853fb9a3e091c717403b8d1e00ea9fccd1b1c56092c7214aab8c4e18a43118aaaa7ef158493d53f58d32107a9f9c55f061525be313862912dd4fc603486c8a09f03cc82753ef91e619329f6c0110016038a9f5c6c70ce5328e2698ca2a76b4ed44ac53e99e9216a29f3c255048e38fa9f2c2870e054f8e72d84411cc14f867388d2104ae39229ded3bb1a664ef46a453df9a46346c21f8d1ca72b4e542b9536da6da2512435c86b0c99481e90388f0a7bb189c90e48ef9c8e347c7178e6f11de39b29edc04b12694f6631383c51b994f5e32793d582ea0fb29e9c015001e039a0a2c14502d94f462ea8492a79f123c2048672a79b46f424753cb9286316c6288b4f2793093c60a53c7878a2332914c06524514f161ca82cb1b2d4f0e00782cd02c24a42629c3b718a547b6072820d23da4bb2885c54122154e1e1679386a783116474f53bf8c16213a01dc03b08394eee9dd8ea308823ac29dec43f1a714eee22684591d354ee67248d2104a2386a9dbcfd909b14ed62dd895c9fa34a7c7e85367876e405c7d29366a7671b1c92d5229a45244cc8c949938c12181c4c953b19a3e4ebe1258e2ea75b143c28a8a368d1b1a343488308a7571a3c20e53a9807e0c329d3ca2b0b6e28b29d2ca530b6e296a9d1c3d107a63cda540c60b0c12181c540486d8c4e21b29d0c7e106194e7e70d8e31048e34829cdc2cd27354e763f1830ea7370e6416791e2a7330edc7d2901706154e5e30e84d4a72b3e3418653938c5220e40e45391a5da03aa9c7c0d3002d442e166910aa71b1a5c8ee492d8cce24b29c5c395070e4b529c4c79b06112a0e305860915054e1e3c98fbca70b) (ReplayFast.packedGroup 6 0x1bdc3a8890711d5099e16284210872099c64287e12881099e02a83e51fb21e6413342c58ffa0e742ff87fb073e17d41c985ed0ff20e6466d867b08b2197c5c28f9b0ce61a8435f8ff3008a01ac0338061085a2d1c1a582c516862d2c5b48b65063a0aac5808b03044e1cc43d090929fe7336c22c8439169e199602a916a8cbf336c22a845908721a6c34b86670cf60e4c1cc8ff322da0114035806d00c22d1c5a58b5d16c62d9c5a186a91faa2d9437b82ab0cca2da43ee83410cbd19963bc831d0cca21f4113505780aa026266dc92718a12f1e030916a924f1a445b7465f8ff61fe4361892681e33cb4937893880ab03c402a84392042425a02ac055188a336c32f8bc701e2097412186c7170a1a5c34d905718a242ac5e250b38092165a5e2cbdd00922f1436a505798a2415c855d02518a9415e010905398ba31247bd86d5189a414c48250258ffa1fe43a787510e86316266dcc3f00aa4094078465f978e03c412e82430cbe415c84b86c7170a512c33a8c510eae1b444828f2f211230fa5e6ccd71912336c5e690a58ef250da84bc055188942260109120a04b1a748125057a57a01540789025988a2e163fe87fb27d5197e5e380f104ba1ff43fd86a12896197c5c28cd30d2e19ca5c2c0f104ba2f1c350944b0cbe1a9402a87fd0bfe0e7c2fa85ed188a318462a86971f35197e32f875718a1197e1218c3f0cbe008425684011e5e241436a8c5092571dac3a1405580aa24ac5a7459b8b362e125f4cfd90ac24fca495c0f104ba314407882430ffa1fec353844d12561a747d68be9204740a436a874f194a05f63fe8c5502fa3122652c75518b12fa6078892b28961b14117822d0ffa1fec34e8fad089a1a9c4818f95016e15dc6308c5916d613bc5ee9089173d24ae61f867b0042090c4954b858ff61fe4362833f0f9103c60788c14958b00f48db45e5887e1792078c05501e22d3a43bcb5908b62d72078d02310ee1134078874b12062fa412187e3214a317243bc0f10e96240c43b8f2f20461aa45f48243158a2e1481287e31923512c6528c90970b2e14812c7e3187e31345ba8c5c9fef19ec22c9042970b13dc5c287e304cd2e163f186a91fee2e142318c449fef46745504b858d3a0e741c585ed0bf63f64872856f05463fda562c0f10e96240c81186a917d2090c3f48b8528963294648836d1589329633c8c5c9923312422f944f0da12e165f487e901e21d2c48190230d5251041218c3f08b21b4a078d02317d203c422f846108b231341b68c3f18922b1658c882780820e741c58ac484cf19dc33c8cdf197a3e6465240f184862fa48118267016b1aa402585c1187e008433d8b8518ba1b4c33d8021120a242c797884102f6410c2f2807d094a152c5de803d05f205c409e882701e202d45cf832316f52e1633d87fb05f61a6c3ce854b08063c54a1c4267a0462fa413382430ffa17fc1cf85f50bda1a745c28c911f36318450e87e318b932465c2944b0b820aa462290a518ba32443e890250d91324634e87fb05f61e742b4855f177a137c6264b85a8961aa402582250626240c4858f9510822e1462c86bf0d7a3114630901506762f746268c91173e138c8558c4923ae2dea5c2c5c105522e145cf807318921d5484b40739216210448186a9009642cc08d905700e62dea82bcf950d3a475c8d680a5189a3114499905700c62f72859c07d003600745bd8bbd09920c8a84bc90b10822414487869d00961aa43fe85ff073e17d42f6909716320a2c859807d003600745bd8bbd0e6e315433b86f709c21c2447f8c45094a3e6c2c18c610ef23172859c11b02462dec05284e1188a019c089509785f2428c5de507f9082242c36a50258ff2210448587490e9e1b52811cbe904ce31427fbc2f916313f563fe839d07261fe435f8f2905761d32654c13111f12b168eb8ac5054532467ca892318cf15dc8114be980aa2fa413a42c382820b0c3f98599251d307e7c7908497d31b7c3488be58ffa1fec3394bc780aa2d3a5b7c7fd0ff64c52584c01b003a2dba583cb090e562c1a5e2c90b1082165a5d0cc231836307c7cc8c2c96e3012c48d4b158ffa1fe41c8459788b242ca0cec04b0ffa1fec3fc944b0ce619d434d8b15174206743e4859716e106760ce8bfa96e31aa4025819d0da62f845fb8beb16e224125d0cb150ff61fe466d8c8919ae1f24010807f0b2e20f46628b719e5e2dd258ac7fb0ff22c5466d8c890f92115c2cb8cc4962b1fec3fc846108b2325464289278b2e1f22475c67724e52366662844d16b921e618c831d17bd216e60b8bdf18ce23ac63c482d8f4631e461b831717f516562ca8b5d193a110464245958b2a2d4c2258c7c8b2b10f422b8b5480ab3f5421c8ff700aa479ca2a40a1814232142288cac8ac731b42248c6680ab2f1c7fb8fd50872099412d8269048617d42fd8055288e16cc2ca882d1ee2216c6228439087e2f8460d8c631ff20c5c2c4865910f23fd42ec88d317861ea42b187791921216e654843f192920b62fa85fb0b663f6480c854b0ac220b463c8c3717f62f4c46c8ce6905b0e2c1cc830b288e0e4c1a0882d182e2f7c6338bbf18ee04fc42d482d905a2f6460f8bb918660c6c2c482e1161920b618c882d17ee2ec45f2867905c21de4493903c905b20b42c48ca511b22f12416c31916291656a23843922ea)) (q (ReplayFast.packedGroup 6 0x2fba273c54f0b6a10842fa85fb02ee15f42d58a4e842b317410a84e70b021f5c05b817d0d4e163460d854f229d183660a858d849a30ea2c0cbdd0a4f00cc02a8139222d139e10a9441016e16d42fd85ed0ad605f427385270a9e154c64a8be117862b14489452789ce02dc2da85fb0bda15ac332858d18c215ec2fa84210b6a17ec2d485810a4d16362da87f28a4f00cc0be80550a4d160602e8bdc89cf02dc2da94410d4e19940be8933117e242c366874f0ede1fca10ac0b70d4e16d42fd85ed0ad619940be805500be139c2c08933117a234c10a854f0aa632545e1877928760c4c18d91a718c6199c2f242158afa17d421085b50bf616a4019817d00aa2c7410a87f28b0317d421080b70b6a17ec2f6856b09ce16a402f803302fa01541ce83930b0216345fd8be10af6153c293cb1d042b024c01987f90a52149c09a882106d608522c6c05f222e0cb40978587a53a321a2c0c0b70b6a17ec2f6856b09ce19943f944e780aa17ec21085f5016e16d47a485ab0b0230fc2a784e68b0301547a48bdc89cf15f459840b7816e3132098c4e7113502de2c684850b0e08f433c8525026205f43fa87d5167a32542c08b69287a2414481890b1e5e3e5442080b68b1b08f4292813102fa015457187d50b0331e412b824d16d2160461b45878262161c3f08c5c816f1a9c0109043216602dc20085390c561264306858c8c931d2c3fe87fb0ff22b9433986c50d7a306c647873516f9161e66887cb1999160602a8688826304c4292c7ef189904c6626823d187e04c433285250cf61d3c357817d1876209c36689031f2a2dac41792108a4b19ec3a786af09ee05f402a87f50ff2403448289031e5e3e545b588d916762f7c3f88b51004202dc7fb817b0b0e16043068499113623c432485250f421dc43b58c7118ea1bdc47f452595ca149457648d98d5e1d3c0be900d12063e545b5867b104e20bc46c8b4e905f01543f8882e91b31d3c026900a826304c43b7c7f907ee19744104131826219940be80550ede4844571482f8d122f62098c1310f3e199402a8393073220bc24287ef11b233545b08c6f11fa30ac1a1824b06322b6246cc82f0fde1fe424287e102621ff4a2088d912364ba4647491b8ffa1fe49748b65206231d246cc82f0fc251043f78485026205f448988d9123631d44138c3092371fe43a449139836209c63148d9855223645a59031182d23664138b510b82093c3a58903287920be0988665084205f402a87f9198a321466584910066236404e8ccd0ef23c1c2f2821b17920b6441748fd8ffa1fe497448d98cf605f43fe87f918da209c9748c26904f016448d47f18066121480345e5807a4682098cc4d047a1e7c3928665084204c436486670fc21fbca2085e50fe20154344921113c51fc63a88c548bcb19940be80550ffa1c642f28689806612148b345e5894a48447f589051e5e2d3c8158c3e847b1994628413197ca199434b813118aa1d4462841318cca1a6c34b86750d5e05f402a823d19a6322c66f86cd120a240c7978f950bca2dac2778bcf17e22eb40a08063026242148a58577016e2d8a11ecc4d02fa08f42e88b24847b1bdc34d8675189a1abc3cf866502fa01543448cd70ef21fbc6378bcd007a08f447f88ba847b1e7c1c9839916d613bc5f78bab00c605047ee81991fbe08f41a146898dee1abc3fc86cd12063e544898b6b09de23f43bc8bf7175e018c3f887a1164e1a24578848505522d9c11e824f18651fc659080b7090a2d9a332c6650d221ff43fd86dd0ce51cc612590468ccb19943f880550d221cc4038817d073a0e4c3fc877304c20af441387ed23e5209e5728ae10e5a2b0a3f8c0550d221cc462c47698e5e1cd45934665969e04e402a922d169d16561ce838b104d05f633284390b2a3e340be88d88e631ad43b445958e6219940be84390fe23f643f58594923f01542ff85ed09ae245426a47f18cca05f43f888d98b2a1fac39847f18fe21cc402a803d0d220864332817d08720e741c5903b11b22a84487c4c90545236662288d916b2110c5ae48d9888e112c65647f18e6219940be80550bda17ec3f883e520f216523f8c38b0bda0e642fd87990ade1fc41854731921e19940be944316c23284225844711b21cc465a490f82fa1994487891f16aa112421f8b5d0e622d4a48fc17d0cca243c22c844d08c231f43988c9c921f3e8c5ac844d1931209e09a82a28ccb05f462288270cca312421d8c3e8ccb19940be843900aa2cfc7c6809b073a016c02f838b23ee3114483c393073a0aec3fc8749173e13bc62c482788721dbe02a917c8e6301544138b3e8e131dbc37946cf9942322421d8cb48ccb10e433242c5858a1b3c64e843b19591b3e227843d19310b1663e8c81088632120bec43902fa099c5a7421580aa0e741c5821504361a5c151426780aa2f1a0beccdb058a10e422f846104ce05f412786cf2042306a367c69d0cbf2e1460a417d884201543fe85ff073e17d42f68c3f167e1a741f2944b1f1a3f641458b851f360b6435086bf094a152c32f817d1972332c672855f19c21de43c6891f0e9640547c08bf482fb512c350869d0e121b3c475874f02f91c267c684a500aa2cfc14589051206243c3a587310dee1d443844731989217d42f687fd0bfe0e7c34e8f9b1f323a0466390151f022fc232fcba11862) (q (ReplayFast.packedGroup 6 0xe4c9e592108abf196c05a80b70e0a13dc02a8b3f073a17fc2f685d5237a136c61e80d90937206c0fb419d873a0e2c151417b816a02dc23280f18cca311205bc65b016a0e2c7ec855f00aa0f941cc85ff0e0a13dc7c693f706162cfc2f684db01b230741b581f6816b23f44938c5111fa05ec5c2867500aa3cb40788927016e01c405a817d0eae30fc8448f2f120a1b54908832f18c21a94366417b987e02d4078817d016e23f44938c510eae42247978905122503c662a80f1016a015448a862b187d03c661f88fd124e314405b802100e223f449380b509ee05ec24a891f02fa19ec7a688b71e5e210c48280f1033a1924355874f26ed067633d80f102fa0674a1c8c2c833b03c447e80b702fa2e1434d8cdf143a3a042cd858c82f702d427b891f02fa015456d80f191fa249c05b8c5118aa093c34b865e816f02dc0788927188903c647e80f118a22d3c030819d0d5605ec5c8805520dd05ee0ce849b02f61aac3fe8cdd0d7e19ec05a87f920063cbc48290df00c205f436686a90b3230b2355c7fd0ff61a5ca26867289371ff43fd8c8b191e1a5c11ec6bf0ce5067661f817d0d4602d43aa867b0d9a2414797900300c2015411e891516f505ee030803300aa05ea078c0f1169e314461f803300aa067424d80610b332e1434d80551e5a1b1c21b90db00aa17d42fd91b5223d126e05a803302fa01543fe87fb18b21afc339869b182a01843548c5d093605ec626449ba8923cbc4829112833b01840bdc473013103c65a780b509ee247c0be817b0d361d4c392870509ee17b42fd8c3f0eea31742568b1b08e603c4626417b806602d43a987250e0a13dc48f805507261fe45c28219187e1dd478684ad165e1cd458540f18ad6153c59440b591fa249c6288c49016e02d40788c7d191e1dac58a40f1816a312407880b7188a1ff43fc88bf0fe22d92078c8fd016a31240bd867702fa0154078849b033a33842cc874f0edd166633b859918621aa41278593199611ac57145999e5a0c4c1978ce50d4a1de436685931206332c494846b0f5215dc49c419d8ffa1fe435f874d0e860aa43a78859279205f460a804b033d03c605a8c4902f619dc2cc846b0fd211ac365817d00aa0e4c1cc8c7504ae1aac7bd80f106822fd46188ad306360672355c6c70d8630c45b88ce48b3302d4624817b02fa1ff43fd85990d4219cc34d86cb00e24844010902520a62f122ccc6cb00e248440bd817d0b323cbc48290288b331ff43fd8c59189a1afc5ba86730d36317205acc4902f619dc365817d00aa1bdc3a886a311b223f405a8c3f169e30ec908802112361b44797890b108242cc5ee8599189a164c45586ab105e31722ccc7f908d61664572909115be23fc3d08c60905f015434d91c5105d246e35187510cee05f448286cc816b23f446c817b0ea2246c481874b0169126e02a87fb0d36471424d40b582fa2d3c42c8c15049e02d248dc17b02fa2d3c42c8913973a305247ec0b71889236605b8c45117f00cc030846f20ad216602a85f50bf61b1c796806d236a0cbc219843708d616b2417cb85177105ee05b8c45124e31443fe87f902f61fc635f892a8fd340847ea417b82f61fa495e8b848fd3015460a824f169e11bc09c911c82f705ec61f458da1662fc20bdc17b0cf605f462c86a30da505ee0be8055120a3cbc62a891516f6009c0bd84a50b031dc4324449b8fd2163205bc49b0ffa1fe43328581016d08560948fc2816f199461f87f1095a12bc05b8763187e1fc42568c54816f02dc48f864919a6085441347f198a202dc48f87f10c921994210817d00aa0e741c587f9104e085405982a3105e00cc95a482f98aa123c3ab8b1a904f1ff41ce83930ff21d0c3a486c105751fc662886650fe208542cac4e3173d085602a8f0516f6305410a8055049e2d3c02d85948fe31fc461f47f58d821d323f8c74f02fa3144357c6a70cf646ca344c05b00aa1652332c4e118b119263fe93388c5712bc5bd45958252452a2c0c6b50ece1d0a10ac215187d149e8908f150d4e1d5c8064215842a126e05b8c48842b085425684af00aa0de65bd891518a908f68378b90842b015405b891f13b502de0be80550ff60e2c1cc80b70b6a085411e86a70a4e1a6c8e292690f3a0bec24d83791bf624c44818b451f2a00cc96a85810f962f4a2c0c6a712662ec402e85b5084217d42fd879f0af616a456f85950125126e293869b0ff602dc2da8055238a49a43ce82fb047a1a9c10a817d0ffa2f0c631858117c2015c2be8933093622f460d867310b21b14832831b19291606293869b0ff602dc2da8055238a49a43ce82fb07320e2c0be8665042a2f0c2c092d5006650b488b85958ffa14a429087190b2916062da842109222d4c02690a310763e54324833b1929149e11e86a7042a02dc2da8665084205f402a94410b021b4c4818f9512662f84293849115c5160611e8215016e0de4353817d0b02153c5b385271bf62fdc4818f951265160605b85b50bf617b42b5821500aa2ba210acc3f0cca02dc2da821500aa1fec90885810d3647142c6c2fb24d21e722c0c0b70b6a17ec2f6856b0cca0854210849102fa31742a78b1e842b015410a91c5187e2ef40be8055016e00cc10a917305b2154427387cb18c1139e2bd8925216d085605b85b50cca17b42fd856b042a322466b84e70a4e) (ReplayFast.packedGroup 6 0x2e7608483dd1e7d23667708edb1d9a236490e4b9786c242725c9c3dd23d10ca633d832897230ea43244b7787a22dda5c7c3cd28692e0e1e98f0c96ff035414e48b78c4e22da5bbc35d23252dc61fb8e1d1a4609447254b6b87ee09da597cf33165e091493b4b65891a1f963f2848e96c30a347344b59879a1cd407b8910968701546068c070a9e303a578c39d15e12cf6222845f1a5d2cee9fd8e189663015414e4b2f9c5209247254b2982121842593c17103812c867468e87087e3a2258fc62710012c7639293c696370f24466421b84360a7a58ac85f28012c2e1e1929296131c645d94b03a826193a580d37d11e52bc602a829e84f70eb413d4aed80aa0e741c5829e918b1c1c4624ae98c8620440fa4931877224c256ec7d518ad2b6ea0e850d28292b662268d30958f07ec6c2492587be24921f4c17507d12b169bd88f2954313e43264a1d891e176249ac6190ae524ce02a915692630354780492b83f6384a493c0d718a5249639e82c09243187406b81c0923f0864186490f875e243a48dc2cb07b649f2489cef9035d243e165835d0615241e165835d07a20d0247ec36d04060c32436c3c510d923660bb879f0b5d22fe1ed90c4916f143c326485984d2086a417c6370b5116362c68e5e8fe318dc2d547a1827214ca3c6c3d31f41025e09c80968def4eec225846108ae3a72355c43d089234d234dc4551a751a2622c92248ccb18fc0f9465f889e10f469b465381ea4982324c3c507d118ae2fc927a8b3700bc671458d9cee16246fa458182723992194d00308a2449a193c329064d159637c86fd0581157e0da8133006a4fb40718095002a445223ec1b520aa03a400a828b02da152c5c14267808e048422f807c833b3d0c1eb927082fb476c9ef40f18ada482c2b740b59cce094c723409d898e1a4c20b85650ab61dc484d86530a5901ce020805524d6472202ac09d1892015405a84c70b01015602a80b507ca01cc59f839d07161e6448791bc816f1ee42d4407380aa02d459f80b700e61a742f285ed0bf615bc8de84c9098e0672039c0b500aa2cfc1ce838b00e646f42648adc80e702d4078847918a202d4078847b08f24844a2582670d8a1af423186a10d3a05f45a79023188a02d40be8c59182a13bc0398b9e84cf02d4078847900aa0f9405b8f6881e3015405a838b0d3a2cfc1ce8aa1219902de02a80b507ca0e2c1cc87ef016e11dc5f440b79892027605a805507ca0e2c1cc80b701e2027480c856104431fbc185409d84ce02d4a25809d08fa1b14306809d04ce02d423e944b0d8a1af405b86a10d3a05f48118221120511f604e80f104ce1b2c05a80551ed20f920bdc4270b51027607880b7016a1a7402a85ed0bf602740bd42fb88d243b2078c0b50d3a03c43fe87fb1f5a316405a869d016e16c42cc42bd988a31842bd8c4c81e302d434e80b70b6203c405a869d016e3e7c62680b50d3a02dc2d8944b0d7a099c02a817d05f6157c5de85e505790bee05a869d016e16c4a2586bd04ce01541f282d902fa11f417d455f816a1a7405b85b104ce05f42a98c5d08fb027415ecc451876305415e8c6085f7317433c82fa86f3016481b42fb988a305463080590ef240dc490878c84cf02dc05a826709023142133c0b704ce02d402a8b3f00823e34622839d0716026404d805b00be47dc4834267816a11a413340b786f218ac1bc8c45016a1a745c28c15016a512c35f8ca500aa0f945a7869d170a1b2c2c6855f0bea17b43fe85ff073e3e6c2cd82fb06f202dc27b86a102fa012c23e807d1082242c648459b969e0de405a944b0b361b1c622459b86f2166c315ccdb1889166e1bc8c45016a512c34e817d0ffa17fc1cf85f50bda3e6c35f8ca518763054025893518c10de621084f7016a512c02a83e50d3a1ff43fd85ed0bf60de435d8fad0b36124c7ec862b24220bec0bd462b80aa02d459f84f71f1a450c0be862b194a2b822cdc59b0abe013405a944b06f21ff43fd869d1f5a1aec05b86a102fa01543f792110c56138466e89151726408c00d90948c57138466a459b8ffa02d43fd869d06f23eb42708b648b2b1fbc2494379969e157c02683790e9e02dc05a944b00aa0f940be87f918aa305448a8b7b003616546288ca50b1a01f441d874b284e1d221bcc0b528960de462885958d6a19921bccb4f0d9602d405b805507ca05f4026858d20fe157c03e801b06f1157e05b805502460de223ec6cb016a1a740be8055003a11f448a8e81179e24d42f28c7088fb02d434e817d00aa006c58485e50abd02de05b8b4f00aa02d459f8705073a0e2c151847d188a015405a8b3f0e0a0e741c582a30d12165223ec055016a2cfc234911d01b23e3215ec24d20cd02de38280b708fa0af22afcb8f16ee2e5c9ed8b7e88fb13dc05a944b08fa249c35f877488fb02d4a2586d900aa02d403884f728960f940be84930eea1b042c68ae2857b02dc038870509ee02d4a2582bd19b6157c2cd849308f9166e35a80f08b331384622455f8ea6314435a8c58857b02dc038870509ee015405a944b07ca1a74365875708fa124c5c286bf0d960e741c987f90b1a0af45788fa9158d11f605a869d02fa01542ff85ed0bf63e347ec8ae109b6484497785e5211d05ee2f2856e816f015405a855f02f602dca2586c108fa0f94628875713c61636038839d073e)))) (q (q (ReplayFast.packedGroup 6 0x1fcc2fd85f50b5a00d45fa86cb00aa1ff41c5839921de4b0c18386d721da158c29282e309922eaa292c7f915662b0455d8ab10f46149204bc025033e0af402a86cb04de183404b87cb221213763fc8ae507260e641a08ad30bea17ec2d6882d15bd025e012819f00aa1b2c137860d15c6009402a819f0d9609bc30691750142018426e8031012d137602a839907160c243408ad0857b0154365826f0c1a0e2c2f683990bf6421c1838bf10ada13743408acb159a45d484882bc89bb421c2fd85ed17e215b402a839907160c1c1ce85ff0ff617d43ce8693053e401c01782e309ba3d545588ab9156e2ad453783fb02ae2f0a2ccc73308b61662399cc6d05be333215ec39907260d0c02a838b06122d0c39987690a9e31dc61982bd19cd1da61cc8393068631b461382bd19a11cce1cc83930686318c60d82bd19291b9e5b4805516922d441c9839916960d0c15ec2451091067e628819f0fd60af22cccc6b05be32f215ec0250b321f7c2f685fb057a1a3c2b58c4d18ba1b6c5a78c3f0a9e115c58742bd8ff61ff439987d30b321f7c2fa85fb16de19cc2d486bb0db60af48f98ace8db7015461d8c0105be3172340c0550d02300c60782e117691a065e882df05ca2efa171c05518022dec1468c54833f31441ce8393033e0b8c35d8263205e026c09682c10ece209a171c025033e1fac1c9839905c61f4c1a142e38fa601743fe87fb0d020b8c02e85f50bf6003c7fe819903c616a404d86eb16dd1a063e9805d0ffa1fec2fa87f90bf61a040078ffd033216a45b786e30dd620840f0809a8d030174171c7330131067e3f587d3004a0e4c1cc8345033e0b1635d8263234d067e2fd85f50b5a43541ce838b00aa00940cf829d0ffa17fc2f682e300b604b404d8095048600c401a82c50ee6320c26e86eb0e350b1602a839907260d141628b1110b61a046f48bfc8d031a0418b831b186d1a065f58bb111222f82171c5fb0bea16b4012805505c6090c04d81391b0a30ec1228c1485c70e4c2fa81d90bf616b4012819f0bfe17b436d82e31eaa01146fe839d07260aec86a87f90d020264561803505891b6e1ce839305760e2c02a8025033e0a74018876f0132025409c8681a1aa1a0434786e7058a1da2340d0d50bfe0e741c58055053a1ff43fd85ed0d02136c59b82c50ed21b6c3394769873a0e4c15d87f9104e1da462c476fa1aa1ff42ff85ed0ff21dbc09c808515860b143478b370d02136a3b7c7fd0ff6026c399c6df2105166602a838b07321f7c184419f8bea0e4c2fd802f026643d404d809504860114030805d00b607640cf85ab0fa60b8c0da859383de161e40e81f085c70e4c2fa81d907320d0402a82e30b0e2f7c5ea82dd1761161e02a8c3b0a4a443c5e482dd1819149602a8c1105ba2f4a171c05507320e2c183839306820b8c63c8c6d182e2f7c2bf831d16190b8e1718a07137205fc50742e397b2223c5fd419f8ffa0e642fd87d8804b00942c94135809a112c867402d80be0e741c98586804b00b43f68025182a04d45a7825f22f904d63eb82ab033e09543f78c61189a118457389031f2a0cec028d02118890096155819f00aa1fe410f86a9049200945a782710fc61f5c3f78c5d18c231343bc846115ca1b4c482890311fe1d2c02885c10e663162012c2ab04921aa40cf87ef0a4a1b4c481802500a33e543fe87e90ed6311417189230d7a0af2012c19f0556092435487ef0a4a1b4c4828f8718b2009462a87710edd00961248751004a01445bd8b9f00b604d2292c2490d5231342248455188a30fc03087e914e2316462a88eb120a3e1c012813516f50aae02a8c00833f015433e8c00805b1fb4016852480a30aac028819e8b271fb4628452598a231242c9845b0a49164e6288055180219f460a82490d521f8c3eb86d318ba318448289031f0e1d2c16d9015177a2f740a085930062421c02e809506da0d9c84681928b27314402a8c01182a09241388ae284cf21dc22f8461195900b63f6802d18a21fbc2c98c2b189231345cf82671272138c622426788b60154600824304be2d3c00f907f04cd164e36087fd0ff2437a016c7ed005a12b6a298c50805b1fb46248c590b32316462886a3189230b45c289390486097c5a7802d187e1a543ba8b24805b0154600867d005a45e42568c550d2631742c98524927301b449c85f50bf642848228c068d9f3dc43674c2da0422eae6288ba7989211146224ba597562e9c2228ba48daf17b42fd86d69847308c22d8c2698571ff43fc86c105721d32603c7ef0b592fde810827097eb01541ce838b053a41745784ac395262b942c58ac2960f015460a8c01048e2d3a3b4c769160d2fc601a900697df01848364135826a458a5f4c13701d12f3e01a942c979b00c47b743ef8a0e0fba5e3c53d0b8e15aa5e2c5191b992ee6151829f014a3d725d7c3d704fa0b2c779904d03560e24976801724464c2a4f0c395070e0c1a4efc041167e45a48aa40cf818e4e3a061c0cf018527764ee89df13c128be9d38a2e91af1a5c03c400589060012259c00f1ff512c646b84b11af212b46b944b1896212cc74f48d79d72360c2578ea48c8f0d541f6458b96e63b746f743e7874a0f9a098c62d0fee14e4303864711e23b6c46b88031002162c1be8130975b14649eb41758c16260c0ba8b909743193c47d88372525) (ReplayFast.packedGroup 6 0x17bc2fe81ab175e00dc82681b523da0c8c09b82bb02da01a442d856b1e5a17543f584ed0fce276242dc54b1e5a17dc5db8f8d092647f421c87d310b6317c85b8c4a90b7329c64d8c65221e2f8a42cc6f7280a197c416c6ab1a5d020e04183d304fa00dc04b904d0f661d8c4088f06899b2dc42668253256d133668782571c25020e1e980970e0a020c13e83af197e00dc82687b305361be47b290fd1f5a1ad43c68b2f04de3f7c255c3d313660b8e8c189e6812f0ebc1cc839d0ffa015400f8309060e12ac04b8af1053a1a4c0da82e31946206c3f087df0e32216c266882c85c70ebc1cc80550f320c2204bc3af0732015418383090ffa0e743fd83d305c6025c16082bb0f2e3eb2171c4ab07320ebc02a8309060e1ff41e9881b0fbe4b0c3cb879905c6216c42c81dd02c6216c02a839d0ff221a415d8b2f01de2af45608edf151921a63fe87fb0ce6216c3fc82370126484455e897115823bb4546485b80aa1ff43fd826f045a19ca42ccabf24ba4842424cfdf058112ae1d7839900aa0c243cc83d3075e079c424839900aa0c243fe839d10361f7c3e5885915e212ac14e48598732015418383090ffa0e7496189f705c64bb481c8133012e05b48c9827700264a72424c39900aa2612416d25d09291fd6008800b01c91fa68c481ca8fb3184c2038f350ba617e42b647c584b6469a3dfc5b90a2a193a277c62309dd1dc62a281870b591dbe00a801327311da63e287bf0ce51cce314904e8e1309f415d8f0111ae0a72373c3a912262e4236dc56f116615aa36bd40d1bdd1b3e0df90dd09151a7e1968c8685270a4c14c83a08c7318e43a4468186360c5c71c460d9bfe0c646f545ed814a00dc77545998cda0d84165866f0cce30122b1cb3f271a13622b0c067086108f637c823c8abf1dfc412879c8a4b136458c8e1889df181c32544dd87320e2c02a83070f39132631b90e085bb1a2c38442bd8df60a3605484a2833f10cc33684a2814302846e384e31d65028627084e51b6d00b603088ec804b00cc42c401f803e1f540168c15003e0094016819f07320e4c1a18c6118760154365826f0c1a0c643f084c8812f00dc8d2402d857a067c365802500aa025c13b802d01420a343fc9211039e2b0a15ec19f0d96009402a809704ee00b4050902f0d82408415e40a1833e1b2c0128055012e09dc908828d005a17d41c987f90732028403281d91585025e02f802d003e40842ff85f5072617b42fd82dd09ba41b432d84ef012e04e47aa809503e2003498e44ef98b231142708c4889bb00b42af42dd8abe408415e812d039e47aa15ecc59188a13bc5cf428d803e196c02a83990716009400f87e106121f5416e805f005a067c81086cb0ffa0e742ff85f50bda17ec146881b20da0af414e87a10d9e2e9401a8525012a1a040f084dd05c61a5438d44dd95ea03f454b428d85ba067c26e828c8abf1ff43fc87f489bb017c2ff85f50bda17ec836809702723d540fb42dd804a067c00f86cb00aa0e2c1cc921104ee1f8418482dc851b40845d3402d851a007c3f087d5004a067c36580550ffa1fec1c9839909ba3eb4782855f005a0d1441390bf2259157e00f805507320e2c01287e10612067c365921115a21f8436d45258ac23d842ec81410b65137600f865b051a01541cc838b004a1f8418487d5033e4084365839d0bfe17d41c985ed0bf60b0403282bd24220b7636d8ad0851b007c3f087d5004a067c81086cb00aa0e742ff85f5072617b42fd822b04ee0a34160865b057b04b483e906d012a3d5401a81f10ae6073c9a3428d8ff61ff41168673045208ac8a0828d0ec6209a146c19f0d96009402a8277003e1f841c587f90d3e2ecc783876b006a01541cc838b004a0c2400f85ff0bda41b426d82e3083215843408afa84cf00d420c40a1a2660d1411c409d8d8a1fca028c141214d007e520819f003e31342248050812f00c457b401f833e1b2c0128055073a0e7c1c583990c1a025c13980a104ce0af426e801f05ba2d245ae8b6708aa2d4c34c90ef013a43941838b4516c62d04152828c85bb01541ce85ff073e0e2c2fa85ed073217ec2308459181a3334642869921de027487283071792331c15288df051b0b741468ab089bb31b42308b50857b2d2c2308c26803f01541cc838b0f160c2436582730c1a0e4c00f8b4916ba0b7c22486e716aa42441a08b47062e2b2200fc05507320e2c3c583090c1a11842268c0d193a007c39991990ed221a4848874b1ff22faa050c025033e18343658055206a025e0128055033e1b2c137860d012e017404d8099027200d405089d8812f009402a819f0d9609bc3068ae3012e00940cf881900aa1b2c137917d004a0e4c1cc834100aa067c365826f0c1a0e2c61182bd0f960c2426484dd0b322b4226ec05518060c5c5ea44c980aa0e641c583090db62b2215ec0a10d9601541c585f5073217ec2d687f321de0c1c15e887915922b5c56a85b9181a31b416e8bc8857b334422d8cc0812f067c365802500aa0e2c1cc860d04de0af404b84c909ba1f2c18486db1595132601a839307320af41a080550d9609bc30685f50bf614943e584c9284a16aa264c05507320e2c184803517ea0e4c1a086cb04de18343fe87fb0bda1fe42fd87c90cce107420d871b0ade157c26482e30db62ac22afc5ff0bda157c26d45258d96)) (q (ReplayFast.packedGroup 6 0x1adc35d86b91c8a38b473182450632385c56a802516720d1c16583b5210e0c2a578ce45049638b2572c109057d2b8e36f86dd13b12b863d1886c925f238449748b58af622d481b4adf8a32491256ac6dd14312b4e172920483ff0b940ff486f8ef244aa0ffc86f03fd2b463c48fbd0bd217e426d91bc959f1a4c37d8672959b0a4c10c4acb825a024a564ce671c3209247174ac3874a4f62560c637086d2af63da8c569577141439780fd055a218a55cc50f27b12ade29e85c70b592ad69788ab38c363d049424ab19e5a4fa2522c10d0216005c9528a44952f1bbc54ac275152700cc1374a9186720ccc1d04a8d88ce43ba39bc2d90e6d2a2e168922a951301b44bb4a7f8ad23d5a53ec69d0bc929be3d882d30689156620d841d098a12e42ac860294db0b844e94335852e0a4419a4a6b801e002c0cc413f827e0c6c0c14a69835248541c44a0f87ca136205ac0b51c31271e5b08d629373148ca1542e7874a0b9a4cdc3db2559244e1b0891290cb141c43244dd8ff61372149c055052526160d391768d57112c355465f88ae197a344c4510d1125de02a915892e31d849b2496f8062445a264c5c709911dc631f8770813b0f7c04e476f801e1dba4b6c613178d014601b805092370d8448d42bd89860af2012c691004925ae3878c42927b11bc86942f785ee06dc0b74939977624f2173c3bf05cd248e1db91ce92270f5c9574397872e4e6a1c6c38d27890c7e1d2831e91db1a2c9a448eb80aa485a46fc3612251235e02a8c5a919f0b4c3c445158a2a146457048b384fa4d2a156c3c10bb6177427a82ad119e0dd461443e987d2192a448c0d92191223e1ef83a090f30ee45bf48339066499a43bc3a9202121a61a683ec90cb03dc9df477d87561df242dc18f26b1020e1af8082906722847708edb100b498496488868fcf13dc09d476d8c4e2012135c48d04d6122a340c3b724b1195e6b28d6d0afe356a306c3c11bf117f62fe86570c1a37b232bc31d0d0238a22fece530d0237fa2fbce131a32091c71444fb869e0fb2255c3670de21fca254c63d262d120e72083ec86470f5c13e82c1034a0ee41d082d105a61c24118c0c901b6005a09bc4fb23f5027639e84a8812f13fc282898e810708a47b14045812e0f4c1d783e304fa011404181a70bfa0e5c2fb8389060e0c2c1018483175e1f7c93683230f961f9c62f809d03da03640958137057601a42d982310956271c5ed44ab89f2276a118ccb118d2325c5ab8be7089a195a04ec0830712025c1e9904d04fa0ebc1cb92ed0f660114185830704061f7c241926d06462ebc3e58c5f0fce204457987cb0bee17f40d3809d15221e8c54a87e10b51027639285f70bfa42e44438177128a16cc433809d17f2194c4b9409d8ca625da041c09707a6413413e83af197e3bcc04180b3013a08c476c820f00721ecc39290fd175212ac06c80e1019a4dbc2f7883310b61db4545896b14da219453f476d90b6189c3b6886928223bb45354869963621d4534485b8c16216c31388cd0c9a0dcc580485b8c1621a442d8b1690d319341f7896e90b723c47708aaf18fe266a419c3d304fa1c947ef82bb00d2076431089af0c161934479885f03620dcc4668a668edb1db43058a888edb1934479885f166a23341b983c9036229f22f7c5050a0e258a255c09707a60ebc13e82311db2083c65f8083209a00e43d98ba9013a12ac276c6430a0a470c52444ab84fa025c779808307a63bc411888331db200e4276820f209a1ecc87e8725013a12ac0f38a8314ce233443a83c9137512ae13e80971de6020c1e98ef1046220cc76c803909da0ebc1078cbf209a1ecc5d490fd016612ac0d68a6307c6161c7928a2510ca259a2c3c9651dda272a276c3d303c207742554231813a190c04183d3012e3bc413e83af197e0114826829b061a1a4c03c82310f66037c8e8869307a6206c3ef8719178219b49e2423182560a6c1868693209a1be43b182310e323f7c07081f080f30b0403c82ba89573f043fa929c813b207453040839036025c779827d1dee0f4c041929d0b0e33243369169075e0a7434b84ed013a196c778820d1f4a41347ef8103008a12aa2c3c3d3075e09f477b829d0106083404b8ef11f4a3bcc94e810322d213b404e904d1fbe2e0c37c876310b513b6106869707a645645c186f90d6a3d9204ec3d3075e09f414e8ef7041a025c77880831f4a3bcc94e810322960272171c4f912d9027604b83d3075e09f414e8ef71de6020c94e8ef105e20b8c04e8cc8895717bc38c42e3812e0f4c1d7827d053a08348268ef71de6020c94e8fdf22d21a5c5c18e3321fa12aa041c3af04fa0a7410683d3012e3bc48b486971dee32fc022904d24da0c8c2c387090df21d8c46b90fd1fbe041c7b286b51c661db442d808309260b8c27688591525216e1d7804522d209f414e86970e32196c2f7476d8cba14c42f7cefb03e1161e7e58065170513b61e9827d064649b48b483af053a1a5c77b8f8d09261db436e87190df24f12041c3d304fa49b41d7829d041a025c8b486971dee41343878f65046e1e345c18fdf21fa1ad471984aa808b09f404b83af07a601147f483890741011604b83d304fa0ebc0da80831db20bbc1d081a7008a03642c3432380ce01b415d404587a609f40418ed9075e025c17783a1090649b40228203060a) (q (ReplayFast.packedGroup 6 0x74477d8c170c8607d46118c0311662082601cb91266e300a611c63f0c8607641c7934b10412eae60b864303a23bec0fa818702e200f45d54c1b897633b25d5cbab1041305e0e885cb034a190c0fa863f0c3a14f460880e115323bec0af894511774d6445d86c317e9304692b896a97eb14f49788b4f15731044a0b4945831a073c92888039f7242ea3fdc63f0ee216b47b0908a83a307441dec6091495074655c8a990c36190c0fa863f077206941de818f030e06340e881cf24a23ee406480b10bfe0cdc1d082d70f0219bc321853d0ff616a42b58433005a118c67647fb8b923dbc2978cec877b190c0fa863f0ff607641ee83bd157214f431385cb0b5a1e7c4018945113e0cec5fa47fb8c8607d455c863f18221fec60ac5cb11751fee30d853d077206940338113015a180c3fd8055003e3f242e48427243e426a608c53d0c7e043408585cb15661f2c2d64ab996562ae2602c0db24a130062fd8fb7003d2ae632181f515720f7413e8c01031e063447c8c05181f2c1494e4c05830e0ee49288171019207042f580b098032ae432181f507ba0fbc4788edb0c7e0764600800f01b62ff613e83b9034a0dd4780829d03820a4c2f48bfd0f7a1e125fec5b3180a16b2582c27d17f92ae655c8b049803190c0fa81d50c4e3f7c600827d181e1e7c3de87b925ea2002607c5450c7e1dc42d98c058ba23032600c64303ea07547ef85450c4e18fc5228c01181e30342e88c050b59303e2d98c058f3e200c1e48a169803151431f8c0127ba30343cf8c04981b40847948f0c980316cc60085aa980b17443b84c03a18205c2582c7ff16092ae655c8a128f13150c3c44c018b6a1e7c4364bfd877245825fdc34f14452fe63ff8a0295732cac55c8a4a97eb198c4fe4ab9874a2ae25f8c0610b5d2fae39e8fa697cf10a42464be38f3a1a4c7e44b918026002c0b84b5d8e562442463c51d080e174c24648838a12245a27ec0f50c66194c39584fc90ff2e4415d45e392d619ca25bc54116b90dee3a292cf25490a3e1d385190c1202ec383837b15f2178c25b88c7106e220c147437b874e23cc47d887f106e0a3e147837b25252f860a4928e851f02ec383828e97bf3c2416b4bdda3a625025edc3ab03612f6633590ea9073102c26c47338c5220e43994bd58ff63dca5e9c2031db12f46623942e97930f740d38715076a09f45dd9169197e2bb406f8ba9209a21225e3c48b0d863232396c4070baa1cb25e1c5d51e952efe38a900e977b16ec5274bb784fa0ee41ee81a7177632fc9318ba9058221240ae904d059a17ec68b4bb5a07e0edc1658361242648843b7901717633f7c9674bab81c24322156c72f05592e9e3778f688fff141c3ff4ba5a43e054a430cfef0e0e02f45c0837b10c24b9a5cfc76518ad2e661e28ed517312e460a38b7096ff0f141d38ed516e52dee1e08dcc96e301a40cc4b6997520b025b3c4f90e6a4f1a5b1c5050e564f1a5b0c8f115f12d760af92c4958b2b1457c4b598c32033c20990f296a31b0c5a84b55816642c25a9c79925552d4621b887300ce1d125a7c7b90f5e19ca5a5c28325490d761ae80448f8f1f1c04e4b49877203540e04b478c7e49440ec4b458a8a2d0e06580dd002d2d0620385211673508426b4b35877e0fa258bc545030e057487b4101820a040400b4b11924207d2587c0351edd2c3644384e524c12ade31b8ab6960315fc53c4afb803e180a57ac42f0862199c005841a95e301ac2194ae3806a018404a4ad58596456a54dc0b325f1234e06580dd00c2005a45dc63f23f922de1d78fb2910b03dc07a8a9a86eb06d49aa8170855b03dc1e085070c4a0ab46e683ef06ea221447848b59fbe0762440cc5302ce0edc95d8291060d054e13e838505a20a7c0a98f00865f0cb4197923c8fff198c2ee8b588efb0cec795877c8f4b0f5c917472d8dda147c24a4727806e4c8c0b6467f857202944404663879a141c273c73511990cee30488b686330fdc02242ef874e4f62170ca6b200d089e1f287991fb100961778af10fbe1fb43f586b70d76009471c8e371c6238a41708dd0804b0bbc57887df0fda1fac57186dd0dbe1adc35080251bb6394c73b8e850aa60914125914f1c4a34ac6ff8033200d009657882ef0fbe1fb43f5802500b2374c7248e510aa642da012c2ef15e21f7c3f687eb15c61ad4350824504960c6456a833b044e386c0128b3905964e0a113c0590af640dc45e88c111a621f4a1d8663044e1de43968e82867734a46908d0505c3154c17084e685df2bc43ef87ed0fd62b8c36e86df0d6e1aec3508af500b22c04177824b06322b541a390871a5222d469042ef96022bc457a87df0fda1fac57186dd0dbe1b6435a86670d422bec68c8e4f187239247288247067615ec3bc8e13117622f45798fab1e5e3db446982ef16ea1e9472187ff0e4e3f6447f854b0cfe16f4726864305260fcc4104afb8fda1b7436f86b70d762bea580caf50fda2b8c35b8e530dba1b7c35b86bb04962bec6954af58d6e1aec71c8af10fbe1fb43f58ae30dba1b7c35b86bb0cce38a457a8afba10e0d1c2fe8ad495eb344c0268af51c6e38c485b854b0a9e3f649fc4af584a22bd47074af786a6289a57ac04d04a242dc708854b0a9e383401f841c95e700f49824af18d721aec57187ed15e62bc468e4af395c61f7c3f686dd0dbe) (ReplayFast.packedGroup 6 0x1f1a265c5cb117512ee2e587b917e912a60d492948807150c62c43fb8996180a015c02b26e50bce1d48b7a854b200c06680168147028c4ae41d19fb2483c15241b98a0a13e44ca41379c7a0c5c74540758ff209f4447402b8c860744254802b101a0742015c64303ea06e40e8802b0c861ed417980750ba21fac3f087ef012e14cc5fe864f11e2232409b80e101b6470494c8ad912b104de31e8bfd0b6617e42f486430a66025c62b87250e8a03bc3fc83b9034a15dc2c187ad1882318c83e8ad9131e262c312813680eb1ed403a840285e706e401581d10c8616d403a93b484030a8c150803d1f7106e60e8880d0c8607d40e887b500560ee40d2864307c2061c602818d037217443f087ef012e14cc179820102c630e2100cbcd031a063c0c383e10aee05c40e782011e9e23ba179c1d103721fbc3f087eb0ba206340c78c05030e1ed401586430aee25142f588f91862025c321853307c208047a788ef1526026a100c27d181d06e60e887b518ae061c1f0863d0ff2069410081b90d0a0fec35f8f6108ce50bc17982ed0fe50fee0e887b518ae18f41f0820103721a1435f859f0c8612ec0c6818f180a061c3fc83b9034a2c9c57986f10c3a30445588c471f421d1a0dcc02b03a2315c0c68c05030e18f43fc81a50c8614cc8688c47037241c461887ad007e0fea100c1d10f6a315c31e8643128a17a42d486bf030e17ac602818f11f230c41f087f9034a0804619942e840307443da8c570c7a190c4a285e90b521afc0c690d1030e17ac602818f077223e46188efb0a620f843fc81a50ed20804378846708ea2ac43fd8fa118dd1da6335866905ae3c72100c3b9034a08043bb87f280570744321802b095312a42e587b50c7a14f42d4806b034a1fe430d860315320ee44a2815f1e823ee4118849f015a07d43b4909b054525161dc8c5b0381073631481cc8b0718f40e085e91eea2ff42d9452f9afe351c08e8dc08057190c0fa852f03a21ed431e83b918ae20340158403180a063486885a90bd207040e786430a66300a201cbfd0b5d00ae0e8880d0f6a14bc3b88c5707c218f43fc83b9034a190c03a8c05031e12ec34285831df6070428385eb039e30c401591bd081e119c10087f308061dde3ce87811e2e31ba201d241047a2fb2100c6bf077206941008371160a31bc60b900084031afc920823d17a100ae3da8c570d7e167c0c78439101a1dc41f0863d0ff200ac3f687df08ea1fec3bb8c6518d231ac08e8d7d1afe35c48528d588057006421c828b092a00cc0478e1915620a8437c90410e3209f433a866b0d260e8416b82d9040221c47c38f8b120a2b4c20189451bc600ac75e49458a9e2512569ce3b1d420924a1c49459d7e3a7c5698ddc8b0707443da8c570c7a14bc1f0864300ea1a1435f84bb031a301440687710ff20ee40d2894515e6160c7b0803f230e1fcc176942e95e720343da877118ae0f843fc8b270de21ba423a87fb0ce2490438c8af305412c9e24a80311f7205c483483a105e61fca4a2c64303a214bc03a84bb180a1ed43b88945039e00c46764685831e30143b883b9034a16a483885e90382073c61881630d0912ee0c78c05101a1ed43b88c5707c218f43fc83b9034a14c430e8efb128a40fc342859f0d7e30443019001097630ba342d34f18560b5c62a4075901a1ed43b88c5707c218f41dc8c5f0b5a16bc3a285430d7e10a411881c10d0a14c403a87fb007e22d461f47fb892a1ba4614823d05020a8a03ac231077215d40188b271f7222d410180748d0b0ee462f81c10b5a150c2d78c4518b21fea297c64303ea190c2e881d1101a14cc3f7852f031e1fac0e78c6d2532026c0198b051e9e09ba2aacec71d8a377c75085550d0a1de40ff4c6f8cde19c48004c6d980a33b2635cd451a62351c8528d0698d334b408e8d6e98cb36246df8db1286e36ca601cbcd19d914be2e881d10f6a190c29781f517fb315c79487448a5f07445fe80e101b6190c2e8852f275a07d43da85d10aee315c3a292990fc21fbc33f88ee97fb18f43da85b30a8a17a42e883b90c8615dc0e081f507c2315c3a2880d0fc21fbc299850718c641f46328bfd180531962bb8ad5228223ba631cc9300ca23ba4cccd3f1a861d446a0499785aa48aa442cfcf110a36923b4c76907c20ee43a28b47180a09fc15149918322062400b47698e1a1c4c3b4876318ad22a6272864c8a170f1447888a911f50fee9da8999132e26441fd850b1d3d2b561b08ad498c313e44ad41d183a2259262fc5e922dd3176381867298b730140fa4c598e2e1c3c33948039006005a62ad0511851313610386730e1e30f2625c49f1e81312698283e50921311e0e781f4988b3bec0ae903f077206940338c451f7232fa622d03f1df6038430e83b9034a019c80b8fb9093e30dc15287150e2e1c3c3398427003e14cc3d6c4d70f5a136a621c7ef0b5d30fe20f91bd0d1e1a5465b4bf99eae0a720e8c64303ea07443218821176e2fe2110c7e1044130ee3e587d706152fe65fc8a6698733ee414e8c3780aa477a56cd2350d122b6474c4c33872a498a618c18d24a23ee40584c0581923012616ca25069e2852593c5e90a8a2c9a615cf6100621242614c6dd0dd219ca45ac3dd1169309e2a185ac83a307445334c2387720a8a60bc2d720a12eae3e985ae833f067c30141d19756)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9d479b80e4828718440f840e58de2206c24884930a62101c0a14025805600941e9831901ca007c01e83b10c86072418c827d103620441d8878d1ea21fec54880f2804b00ac40d86430a66039404d80250056206c01e8643066e083c26585070ce1132e0e781f0841f083c07280250056206c28a803d0056204432181f1039e1d244b584cb280e3992107c0e501360094015881b007a2044321853515b60cdc0f881cf041e19c63389151227241ca338ce3316761f4c34891950b5d0cde1fb802a841f2a0c552402581ca00ac40d803d0c86026c46580e5013600ac40d803d1022190c29a8adb19da0fdc0f887f50c22454419b8e3316763df47c69307041e4fe43798e650cbe009451f43378e9205764e88e9113c50396015803d0762190c072831907a607240ae423185ae1eaa0e4c27d1ea207c431f81cf181a0722100c3d304fa0ec479080db0aca1c620aec78d045609f4425836f07a60c6400f881b07623d440f887fb07422e9c31f8337030e0b5c3c085a90cd619c43f98f7f04c609844448b0881cb0804118820101ca00ac1d8815d0fbe1f4c36f826905d2037c57942e985420a7462c83950f11057610080e5005600f4321815d05d21fee0f883f324fd0ba61b783b100ba2f3404a8205263e09bc14e8717215227840f8863f20420ba429e8ab884030394015803d0c8623b440d881104021f4c37586df0ff62a762a181f1039e3fc2100c20103e124460d48f7891db0394015881b007a190c465c533111333b40aec0df019a07c41f98b468287050c0f840e58056206c01e83b102ba1bac072826911124d7c447d1e5054122260ae80e5166e09a436f86eb0fbe00ac40d8643007a0dbc00f83b11ea207c41f9863f0c2207640c68bcd012a15c4186802f0c3e2f4415086030df61c6225dc2031fc23bda1d9cf7d0b5d0dce0f881cf26b10396321802b007a0dbc40d853502ba1f7c37586df01ca1f4c0f881cf231e16ba072c01f076233b47a881f107e61fd431f861103b209041368203040a3e346b38bd101ca15c4054901a82bb00ac321803d02b90c8e79b8fcd0b5d05760f8836f07aa057429e88a506e6073c60a935900ce3cdc8c8832304e90dce31f81d9031a0ba413a826f0647081404a42e98c7e42a481085a882bb0574100823180b645fa100c3b106de0f540e7863f034e2f0413a80650226408413f81c98b5641cc5d3415d87aa18fc1b7881b0c2207640c68143012a00bc10282a1251223b479c414387aa18fc0ec861106de2f045b58275040e3cdc8548ab8807b00ac40d803c81e70f4c1d88fcb0f1a03cc7848f070f563eb2079c3d304fa4a747e5801317bd00f601588110c8600f418c924106d61d2407981dd01c23bec81f896b022a05747f482a51e462d3c33981910a66050c6764191885a174461493f10b5d050e216805d00be16bc3f586c881e7190c298803d00560c64408874903ba03ca087d35d021e05c206dc2a30d2e0a7201ec1a5005620441d8832303ba038430e8efb07e60fdc0a780db04fa3c8414e870f0e2e07e402a803d052647fc5a782c702860dd429e85cb040206444258bd5245e48c40778f6b189a1c940bb86030d6a18843f9878b0ad2135c27b8231272607242ee91f4846308c42ee8aaf153a244427a83731196222417442318c9a23cc4448aaf153a23341b982e8840300f41d98f0923b1036e015832307ee0fcc77d81dd0762190c08a820101b6172c54c815f111e0a9483b806d20e5036e3de81151df603845c88bf5097600f4018803f0462036c2998aad0de22b4a556c49104ee44e225dc171111e4c62100c323005620443a4896b03ba04541fb83f31df6187407081a50762190c10085cb1532057c25d82a50ed217cc9998717164e33b429984c7255610a43ef84908403190c08a8b9117ea00ac408874912d608045564bf58ba241f42998cec84032e4401583b10fa61ee43d78fcd169e316410082a1001e081c0498b6c955b2e447a281150c8648f42d78f37155a14cc236846f04ea2db671989e4954b2a944e84aad89ae136c676803f08d2483a551cbd518b12a4e9928c58864700ac55683d304fa2a4c0d2881107620fdc5fe85cb0c362a6455187bd17aa06445fa8fcb0f1a0c8c78387fd1f590646119819120ed2a8e28383b30e4a2a8c53383cf077a2332551caaf15522a8a1d9c3d304fa06941d88b8325720a7415181c116da0a4c1d98fc50fe52ff6283802b10222cac533887513952fd613e81111f76003414e82a323fe1a5c38c86f9245d2e9e2fd932f07412a8e58d8aa2955b00ac54988110c8614c43a480f3822a2e9c28380f31d222ab2079c0f31b492ab63ff8aac97e316cc3ea85aa97db11b42d44bd18a864cbc8288672974f280450289b709fa27f2593c01300ba01842d78785969e1e148284af3812a01745f84ad3a2721fac35d902f20e5036e06d810f19d908c63de90e320ee0a740c8818904612ae69a887f2954b278c5c789e695270774015499588c2115469844f3884213ca4c7ceed1379262e07e81cc928b122c01a8492917717a4610488f83220624152480386da2e9a3fdc6730e9225aa3e3c6c30d6e124a3bbc79b15711da629e85a900d6407a342c6d90ee918161e283bf154913ce312849909f213ca0bdc6050c7e069c2e89381150614f49558c11097605ec97845838c7a) (ReplayFast.packedGroup 6 0xac4e540bf908a02fa2e7c9fb005628a44de860905e70f2c4c5402b9496280c0158a330c12189455088fb106e173a015ca3300561894501860905e626ba338c3c1252504ae1d493d8818b0f8406880c502562d1a331c63f228a184439286628057076c015466381de0d6a2e7c3c1252627da2c8d2410f2e19ca2c7c4a127c915b63eb8c428a2b09bc8af827487f71f5c603400584fa00121f9c5c9203d0f5601983d48437473410d43ef84062f041ea826f00be4e6406484ba87ab00c44f091d086e700d420f4025804a25921b7caed18e50d8e6d381211a410d6e31291fa866f364c6d482491b350a061408ffe85d30f445ea400584660ba400283a0864718440c782b9068d0ba6169823517490a76119878c8473179c81642319c6644e4249421b8aea452c186420d8c7a4512092c64f10a60492103c53d041a081c04a421184fe02c2106c035006215b2103c05d00c247f2102c7c30ce505762a1815c83a342a42d541c981ea26da0bdc189151505763e188ce81cb3ff43fa80e48287386c71882491ce1045e31f81f081e74ec472340e5a646064a032c5531a0d00f68cf85a8804b00f401588110c86206c01285cb0ba21fbc3f5806506320f4c2e78f5101ca026c299850701e630344f28a41099a3f6456c40f38c2203ca072c3d304fa17441d880e524da025483682051e3103961d885d1003e0f4c13e87ef1ea20e8418c87d50b9e0d8c997863f0fd6206c408827520422fc4265818717be3f2a032c03d004a173c01e802b004a172c9c087eb0fde174440d88110c860f540a185330a0e019404d888909960c8c71984cd245244e41f2815c80cb00ac40d80250b9617443f787eb007a050c28386430a660ec40728117266e019400b8fb9012a02940e882751482408456c411787aa18fc0ec8f6f11110396121802b103600942e887ef0fd600f40a185070c8614cc3f087d507620f8c145800b003249e406f820501ca22245fa82e91c32408401a86a10aaa045c33e8f87120a1b4c590835b1ba9050e01583d5034e00942e8801f007a172c9c087eb0fde206c40886430a6a2b6c30f8749028649e420c81cf02f6026c1918a631c6613347e7922923fd05ee93c806502260254056858f02bb2b64520406580ca016c13a41438056206c4088749004a172c321803d0c3e174456d853507aa18fc0d3801f0fd61fbc30881d90b2206340ae800d0286128c04d82390df6083a0aec63f03b2063404a8b47015233b20a1c00d040a128c336928881cb08141374025807a190c01281f0807301545b54025805600e41e9831904fa009440d8811076218fc0728143039e05740bd80df1fbe15143b89325114a1ee46cb8c591e0e086a0bdc27d07623c8406d870f169e16bc2d6842708050576015803901ca050c1fb80ef007a00940bd83d304fa206c1d886f102ba01c40478fdf0ee24c943dc8c591e4202cc2f7812510a223d41f7415d9e1609f413a8277057208b4102884912d64c94339414380720394085810d005609f440d803d0762050c98d8f2101b60a7438c914b0df2096c5c1414381ca00e401580251036190c2988507007a05ec18c88110762050c0ae8fc10b36298c53386cb26120fbc38288f512321cac3ac415d9036141c18c827d07623c8414e870507ca12543658a6307de23d448c875e8287039401580251036190c298803d02f620443788f1f16d646f41b9879f14c6299c1f788f11db63c0a072c63f034e00ac01c83d30632206c40883b11f961e3430881d90d82061c78482310e8500e601c81150072039493c9281007249e4015881b10221d2401e802502f60f540728643028625ac1fb84cb064605743e98a9d1851057671984cd227248a46244143807249e499b803d005600940bd80e50872206c40883b10c8614c428383f702861f7c3e9930f06e630fc0b683231c8e4ebc6354143805620442499139066d00e601e864303e20394321802b076200f40a19151103620443a481c912d600e4012863f07aa0fdc0ec818d0aea41bc8a592c7053a0a844f08717169e081c5978ab908de0572103c7df0dba0ba20e4c03901ca0094015881b007a190c29881f110360ec431f83d507ee07640c6911720de452c01a888f05421ba4349848b0b4e1fca01cc02b00720394012803d0c86050c44481f122a2206c408874912d60ec40d3863f07aa0fdc0ec818702f60634152840b01be0724103820d04220cdc3c28bec866f38cc191c9d10cc6279a103c29d05420e7460d83fa8393150c2cf8c29092100e6015881b0c8614c41f983f719da141c408874901ca009401e814303e245440e48291053600e45a380a90e06081c107ce331f9e2bba103d307248230a20e4c5070e922cec0ae40e580560dbc012803d0762190c07284cb0392022410387bd07a22ddc255907714de0dcc12d8be2840f190c01581c9011e02241d8836f09961bc4191826f0406081c0028115266e18fc1ea8fb90f0a2e9c2d641c986de132c3788bc104ea09dc032820706461ef41e884ab14de0dcc3ce40e5804a1bc4015836f103600f41d8864302860394044808f0392463412d824106461fcc33786670cda354c152914d02824b1c3ce41c980560094321803d01ca023c04481430de20dbc13780550406081c00281f1076218fc1ea81d9030e1e147dc91cb0fe503960a186f106de)) (q (ReplayFast.packedGroup 6 0x252405e894e89fb205c5338a63149607b44b281e509fa272a389c713101e298246cc1a5077201d2389ca670e26298c53081e911b2077c4e548d99dda2592462c9cb10a3296c422ca670c5e288a389ca6314ce28cc343d327135d07fe34381fe8daf0bfc350c283002d198e80b81c0800b0f641dc81a704fa00122edd36918a50276320809d0e7a0424572833f0e89160e1f0887f0e8915561f081a70ff209f482681091de61d145b882ba89e71cf45ce44e78ff20f7c826827d076a2494904810314d24854506936e85e713e4179440f82d2058495281010e890e7e141893687030ed413e8b3113090dde1b38229152e29144258b4b2621054e5828a450f0100160028bd50e26487c5d491ae800b09f41ec83b9034a3c0414f8aed019200141d082bb021a054a18ac087027506b665f8ba8831f22849494127946e20544ed40c591be0e7c36b40098012292a015c9ef12b649144d44009818a139c01580c50012063c0d681270c4a211447888fb119220dc331828b051e1a84949428b8bb625520d6c18f00560314304812705de259c1478a64805720340158609024e063c1d3862505de13cc512418f818a2362093c1ad146500ae06280090c1200ac308858301de0c540c78625108a23d442882ef024e259a0c7c18f004a0f74304894f13f20cec3fb862726da1264478879f11920a2c29b889b06ee4f6218ac0090c2203bc0158583018a00940d68957146a27ac19d80bb248506b600480c5004a07740d640c589f200240ed80c5035b18940d640c5805600241ee81090c2207840ed927f02ee061c0c6831507021824321827d018a486c94e82bb1fca1c9439f82431dee189424c884511e223cc46488c309e210843da840f0276022c3e282c5012205ac1508e191f121c1438c86931aae155425a843f887e2902207c7b507ba042493f818d0c2209f494e921b018a061c31f81390a5a17443789071269e1244618840f189d21e60f08a328703182443c89070c4a2114479885f02f22d8c4d888c513f10c56004802b07ba042493f818d030e076c0f08611101a05dc3048879120e0c5431289d0862b18244d089e913f206841d483bf16361fdc313936d108a1c9447988fb058220dc13c8649062a0e02483c27d1e7e485494e82bb0e4a3bdc10f93c7142a0c7c51248798c1228d450b89a50c4a2c6c422872511e63cfc42f8b8113d516ce9ea8ed089e70efc6e6428b8c7e07642d980ef09e508061e882af120d073610482768013272c0e6864303ea204400441cd801224c40e684ed04021824314864d11f620dc5198b0b13ed08060158009126207343218fa70e7e21e40f941cd89da18a41458629005613b40f3898b06321824314864d11e6217c51189af14260f1c5ed82010399262e30484ed0c9a23cc42f88f1119200ac106835d0e4a26bc509849909ea2f6c100c0ef01660802498c02b17d600260048a668f4f0d3497d89e882f327d45c089ac801300240bc88f11db64864531428b83ce06b64e889f682f318a430484ed0c99002640d87a71036299c27c83cf005618a4304864d10d623c447d879f106e262c0048a3313ee288c1d3850a80131824314864d079e07344788ee10c6a013c4fe81ad11e6230c08d828b12621c145118179001127f65198a23135e0ea4285498b9dc218d40bb8f5b0e064bec519819b13152746304864d11e64dec4d749c18e764ac24c5c34d0c9124de1eb8fb2911315d496a48798772035478088790e3108de11b82be90f30ee413e80d501b5219613e887882cb05940af80bf8206041c00b40098c1203e45ca84b5004e002405f481586ce08a40489312900b0154002473387ae06941dc827d01aa24c45ea80db00f1186e49b82ff10f105ee1eb861b1dc23b6c9908805070e0a0c1198f4102f60702381c36122e11b5e1b087028bb70efc94945cf963209c21e5c40d0ae109ee2548016805709ec4fe83bd0796009413d802b0b9e256c4f7873310ca22221e5c27b13fa205413d802b07962cb40f085db0bba141439786d715510f2e40a827b00560f2c0f089c087970f2c276898a911327040ee89a8902b09ec4fe8889005609ec40a8a4c911300ac0f0827b111126de39a84ff119922262c589c089cf143c630427b911213b450186090056139c4b2873304f623b60ee89ca84f7139c44488d914c609ec4d748d9804a27da2afc55f0fe5222640d802a89cf280c01588110c12206c27388d9171e508a273c609038618a432688f11dc2139c44448d983c22732465c79b02d24b0245bc70713ed229652185bb14a9223e321941a89cf0f3427341d183a216a2444ca051bde2732440c6251089218e0d4934c90a718645a048498d2e2b3219ac055066921163048aa0899b0fdc266435b89f20d6a04bc507012d06e628381b885ff0bfc61b47fb8bea3002277c5b709dd1fd61ca888087a30f4445b4605878618123f4c02514b51e162348ae2842b016c10a478184fa212a34fd26b15111a6612f869e81070f5c041459987ae1662031c06320bd11f601b847c8abf1a642af475f87861fa2098c5b702611d6631388d88e1f0f744244703876a2eba357c4450d5d149e21d85268da7016c56546a1877e288233ec4ff146d00ae0158a4a8b9f141c4ad402b89f200aa0bdc17b018503f63048b668057280c52585cf0056182407e88628057) (q (ReplayFast.packedGroup 6 0x213c11f821b1c6502f62e89241162e18fc1ee904b0b5a16bc62f87710bf6109c7ef912f0ce6102c05e86f1011e2e4205ec0ef109e3cb46cb8f112116194467e919b1c65025e32182d9164e296c58b81f706d618fc3f483dd034e49fc0c689ed017a089c00f82610f96300c32182d9164e1fa452d89ed017a0f7493f818d044e2c5c0fb836b034e18fc00f82610fa6145410f87b90f3e05dc1d7924116d6304c04b8fd9169e44bc66c93b5114a223c2b29197058e189c28c87250a660c945778a1884c30dac92082f10fe61b7c375912f057601e41309021061a16a451590392115089e32182d9164e1fa452d89ed017a0f7493f8187162e07dc1b5863f034e1bc42628a5b0bde190c16c8b270fd227b405e86f107ba2c5c0fb938106d60ebc920904b0fe62fcc0478b47249e1c945338b1b144502f61ee927f030e063458b81f706d60ebc60082270f9602f24f6c2d9164e0f7493f8187031a190c58b81f706d60ebc2da85d10fc21fac6008c03012f0b645938b170c8607dc9c0836b07ba2dac1048fd9168e2ddc29980970166193c57788f3134e2c544f642f186d60ebc92087970fbe2e0c28a822d0b2244bc66c919705e243445b585a9012a458c01a908a844f4a743508c01072a2e0c9769237044e28ac1834c03812a00cc8c24c01a53a1a841ca92de8b434a1c5a744c58f96169c2d084c5011e2d1c0b68283227e0c32262cb6b0922124c02a84c523612fce1ee81a716d61b8402a88899ebe336205ec5d10ee2412c92083dd24fe063494e86a1072a0a14897840b111230a405e4bbb847207620d6c3dd034e09f45dd83b5035a2e720c5c18b06bd1e6e4e083b717c60aec16087391f5a1e6c5f946a18d424a725feca6b222e06640348e3297eb0a1416045899c06162475342378e7608da5f8c50718c12fb63b9876b27c20afc5f5c05f01252f8e1ca8a1f225d2f7e02f914b253a15d44f04bd18dca2ea24e7d03f26e1267e4cf89db1702273a1d6c3ad0c1606ba4bdc5ef0c9e25ec47944bd8c3a129c8ea81c1029212f21afc35f2621062e114884b03160d7c0c2828314e6005a5c7d099171e0afa5e6c3bd09da1934479885f02f20ef45338b63146525ee4b48aff135d25a642f941112f625a257fc8f310be23c476d860b24722bf657e89ff15fd160e1ca82cb0b052efe81f81f6975f3e949704a7384124b744f04979875e4dbc1e88a6a8dc308b4370827486d329cc4bc885f06d12e9e53592e110ff0e5443f4abf90be492c4fb4369a4962afa01cc369075e00e45c8497ba80225ea5d2cc4f18ad2e6624f8b469723043408583dd034e09dc13a82af04124dba427c99f13c6253442789ce971f0aec7848f070d7e44ba384c10907ba069c13e83b5173a036465f8708970715949614a0d84fa0ed45064adb80d62b6a5bbc28321752dc629e8f3c962f0f7458b903f1fbe4b3c5a347c98cd6199c3e44b2781fa280c59388111642272a4a5d09d14cd07260e4894a96cf17bc3274b518a0e25925a0c6fd0e352c9e5018b2d164e2d02588c3b716212d0650180fd16812d2e2bb93a4968328cc4e58abb14c5286e50d862f14992cc606c8bbe965b03f44e542f38c120bca593c80d1643162c5334b0b8c1626ba584c60714a52c16052801695e707cc493c92703e903f607e8a02909f182c42742d78f0e0b5a577cad9204209d2571c26f152a4d6a56dcb51215a315a427c519109d295e7d292908dcb1b9452b4ad382724b5a50fc20b271103f650f881101f929267198b2f1926452a0bcc179149103f607e8a328f8f1f1c3e44acd91e23b6c50b4acb839e442a50fc0fd10f2287a557c1e1155b190c4104a1793fe285a50fca1f12c92a9640d8a3290a7296c31193a5249225921d4c60b07522aba07ec0fd142520e688581610292423a07ec0fd1405041642f84ff27dd03f655280fd101a2ab442941018a42041408080cf10712ab631283a90c162ab45314ab9830a442a07ec0fd14cd2856080813b23aa076243bc7990a820584110908e81fb2a9407e885383b626ba07ec671154a214c07e8a4a90a7182c1e080d9142a21dc52d8735240e16d49d285b90f32214c5204a158c4e0ea45cc8a6290ef0ed41e0871523ee28541ca838f04fe49445a381012456053c43b467193ee19c453388a11db62dca557c625155b14145bd4aa592ca2a941568a0295531e649504aa594c62594501880d143f1ffc5334a0f8a46036438a8a0f11211f0611483d706ce1edc3e0936124621e9499f8c4f0206041c0a386eb002e022c13a45258a46287a10bce19042e1492127c24f1b212a862ea84071bee127426c92c310a52a2e4ca8a8a953b0e1487f4995953a26544924a9d889e116c22e8d34952f34fc9bc84491a6d2a2ea018d3c951300fc20d4a6980d6065252ac08d010e005a515c1411f5d28560688c7a940f092471a49fd8206493a4d1c9a30ce527e60488521027527be1428f0e93d30e54167807893a30f6c99a41c981ee07224d1c3d704520d9c5eb932c931f267c1aa89a286a7263c1a98f82931f27541aa8a06931727941a98a22920f241c21740bb8176206453049499dae202c1d489a09263263c4ab49259d423adc22b8d3e920f158427e482da77a1bdc4164713934a28ac0ab8a0889fb1afc81082be817b109c24840bb94c213f438940b9817a02ec05c89a0817b) (ReplayFast.packedGroup 6 0x259a0a2c109026e1bb4291813b01a606340ed8bc907ba08245c982bb0e761ce484c89ed279e0c3416781452652124a104c395070e3f844aa928b167e2eea09bc6ed0a461e5c3c88ba90fc20afc3ba93b3092501c601c82d9164e0f740d382b30dde0db4038801f14ae0edc30e903f026e0254009810d046e08ac789926d00ba09bc1ca88b504163f64092830b0be606d495f4137a07e0db41ee81a7182609dc13a822d04560e34092c79106022222038c2d9164e00e4159836d0dde0ddc321851f041201c4044808f14ae2c5c1c687970f222ea43ba925b138208b4077810b1f224d9c05993a50d922d440928e03026e26221c6c76f17624e62104c36d0dde0f740d3931318261b8413b822b00aa082424d83b717224b3c7d293990f223362159ca57076e0b64593803917920acc37186d90fda1d9c3ef838d1f610ace16c8b2714ae266c58b903f00721d041a687ef0fc61f5c49189e515aa4e9416c8b2713362c5c5e48aef003e241c159836312b22bde27f9378856740fc1db8bc901e60acc388877495df124c24a8f2d167e4e7a56ac2d9164e2c5c52d80390a3e098416c8b27162e00e427b899b14b6206c406864f150f23c447d8edb106e0fb40be492387ba026c8df80932502147c0ec823700be0afc2f886e51f6a2ea21b1c3631cc91d0616c8b2714ae266c58b8a5b207e00e45e488531246279456a8741142f190c5434741933638cc796903f10a62c5c1db83dd0e82124c24781b50fc22cfc2048a17061227a48354ad58c86147c2ec826117d9248e81f8bc910a6187458b83dd013646fc8d58bdf0a3e07641ca82bf0be6248c3b184da957f17a49064a878bb209849f04a578072206c9b94a498ba2494a159c3dd034e042c08682b326dd285e3b78bfd116927b62908b3f091e158e099856293370b2c1ee81a7076e2ed43d5891292cf4b9418747cf806648ea364c7cf08e61b22452d409278e2292400c64b11e223cc76d885f10022a1a48fc27504de04e40998091276d063608483dd24fe06340c38b47039b033c5bb408b8116073248dc7c91f620e5416791050581214e1db810b021a405c52b4765872a0e1c346475d872a0e1c96f46eb9466299c4c581748d1b1a347d845a181da247a2b2c853135d10563cb87910f962e92110d14b230900e60d382d9164e190c01c810903b60784384822105962b541b0859924422084320891b117e1edc4e8818504521cfc4cd80cf1226389c85d83a3254a105409d8563230910569c082d9164e190c27b85210bb21fcc37992cb029e189432688f311ea217c48c81af0eba26b2110c22105b22c9c01c81090b421d1438481db07ba2e0c2b2871b25661a0c333869512ce4a8c1ca83871fc20c3c3f7923f238e4b940769039006204ec29090d1082a050c9de89d8882b250ca03422185b22c9c2d08c35007204243a281db0c8610541b682210fa61f7c36f86eb05e219cc16792411f6a29ac0cc814524060c2a110c36d02121d144b3876518ae313c3c89241100e1fcc0cc92030441259e1b690f1182600c4076441585b22c9c01c81090b421d1438481db07ba4a8c1c38415072a1fb43ef8955a5be4b8220ac2d9164e0f7401c81090b421d14951838703b61c2420a8a6b15b6327c2c180ed12aa2e9c3f19007061e2cfc4b342018402375a4b3c6430bb20d7c52049558a421d0409991ab14aa158c1c3939d22991d06249848f0fde1f848924415986a1d141ee92411f4e06340c38741189e1a842c8841527fd223e27f8ad88dcf276457b8a188b43190c01c851583c22082262c03f061d12f653580ed04320c3a1d9ca2f14ba26ac30586e686bf4ef42dc8bbc826328ec51c813114850bc63e986df100e19ca060c5210de2024406089f88403396473a92051ced00e616c8b270c8600e41008811123607dc0e7903f06f5080610d836115aa0b2c0d388df07ba07dc1d787ab1226243c18492df01da05b402a92b30e0608041af8015171e1f543e992f3167e038c248923682fb285c51a403985b22c9c32180390ff220440fb8b1705e2160c4c2817c85e340fc1db87f907ba042c0869017139e3e9461d82b318ad05f616c8b270c8600e440881f7162e296c81f83b7259e160c3a28adb0bde28cc0be822105e214cc192c2611cc905f616c8b2707ba0edc0d387f9074232ec192834d0fde1fb491f82b113ca250c1f68b3f114e12440be889f09de28e2192c745076e4a4480b806913ca29243ef916506110bc658b874515b60f741db81a70ff2160c1d087ab0c3a190437882f123aa129c25e81490382416c24542f18de20db49898c1305622e7a110c36d07ba069c3fc858307421d1456e85d904420ac42539312858f258c4b3895d12aa25643038513163509862db85b91471089e10491848073190c01c821b83ba2082079c10b021a4e64a05836d043100e601c82d9164e190c0fb831916962d9c47980bd92ca2afc4d7409790fe36bc185403985b22c9c32187e914b62c5c0fb836b012e04340e785ef017a14cc079821b0f961f4c28a803904b6462a10dc10d06d6086c28a80392042096c04a8031274216ba10dc7eb076503ce077864303ee213c04d80f319921aec333866d099a1c6c6678b3f246d02f60e7810d021603bc3218b1703ee0dac1d7863f07ba069c05e87b90f961f4c10d8039011e3e943d585a08437)))) (q (q (ReplayFast.packedGroup 6 0x1f7c13b4209845a1b7c13a41af976e07da022c039008a2fc40d74201801202d49e68a168367188c32688fb106e23c476d817d10f60bbc51241af8072002416c8b27103620340d3816313ee237c5db93a50dd626ba0b1c3bd14ce0bbc51940a18c460b64593881b101a0f743cb8791077a2ea432682c111e223ec13e82851db620dc4898afd02fa0e9c533898b0c91011601c80090c8606e452d80450a6a1764192404580720024022836b06c20b6459383dd0c8602842988163021a4a048a5803103664dd40d787ef0fda25120d9c7e30089058e8df853107ba46ac3a281d9070e0a145c785e703ee4a5c02f82bf1e123c1c61483730fde122a050c039001201141b582d9164e0f740d386430142042c08685310fc6058c0d988d7281607da0d9c643001206e429887e301de09f415787ef249a46f4a058b3b109d058e0b181af0fda16520b1c1630fde49320b1c387072a46f426240a1808a0d841b5803900120b6459383dd034e190c29887e30142034c16082bb11ae4a7495186c100221d140ec81f70e86209c2f383b720d20a0496640d38012296c31181b904fa0a0c0738ced1326255c4a78847051502861ee800b14d64a740ec8395070e179c0fb8163268a0c3a022c0390372002432180450a6a1764038c32514b5011601c81b900120b6459383dd0c8601c4085810d0a62189402292811f4a02849cc8fc1070200ac05c8d6281431e449fa80a1249a06bc3f2404580720b6459380710c8614c408681b9008a08548a583d51c321c7c4e389f6808b00e432182d9164e01c4298810d00120f74022875d01a649340d787eb091d06be7b3909e81a746f49d4404580720b6459380710c4a190c29881b90f220ef432688f11192028402287df01a50116022926303ed034e38f80d31f9e298a069c0ef0e4a0ae41ad8e3313b5028613e8285055e46e438f8c29041d01c616c8b2707ba190c03880a11976024c9368395070e09f4948821b24b9028601c82d9164e0f740d3800b07aa00cc018822113c21e5c3c88625058246ac26e8c4f226a0f441db8bcc80e300e40dc800905b22c9c1ee864300e214c405080d3057642640d787eb0dd2107c24641af8c8614c40dc848f237a051605a89e481a709f414187651fc2039c8de8ced091e253484c8e3281431e5c3c893f501420aec84c8b64814309f414182850432039c6148ced016a2532038c0390372002416c8b2707ba069c321800b0a6201c43ae929f05824a74676872511be256c4b1895f12ba253c38385b7160501c601c80090c860b6459386250a6206e41ee81a70f2e1e441de8a5b0c9a23c476d807111be0b2c2cc8913225e1ff43d582c107a20edc39f8bcc80e31e4400583dd14d64a743a28395070e09f41428b8f15fa4bb45c18c29091e271c8de8e1880730b6459386430072203403881090a4602841bb86ef06da2704045818d0182176406981370fe61f2420e814517261d8ca0c414582123f8412d82bf0ec6247a09bc7970f2244bc5d48b9281a702841b682d9164e00e403886ef0116148c0848643031a03042ec8c13138210bc20e8859148103061b686ef0116148c4fc8091018e304c13a81370456497c00b849301821dd43ea88071751028603881db0072148c16c8b2702122f241ee81450142034c1b087e323560e541c387cf01324b942b1830e81a7034c04c92e5271649b2069c0d3006600c4569830d13c21c443c880788143051401c80710a460b64593810907ba0234043818d035e0d848d586a10fde06cc15f9099274a02842c041b385b22c9c3f187ef0e761b9489787d7100d06be16c8b2700e20514046818d00721bb40ed852302122f241ee81b3035e08243f98b9323561eec39c86e517ad06be16c8b27007201c40a281b3011a063404386ed03b6148c0848bc910360f743c587970f2208645d482bf172627f484c838713c2122c5d7814f07f2076431093a52702192c51988f314ee217c46a81af0aae2a120d9c08703b6148c0848bc907ba11fc3f08209172641bc3b184d8828b06cc3f682d9164e00e4038852303661f8c1b081090276034c0c68145120e190c2ec81db17921f5c1008b930eea0e541c38711241e12f442c83b31475080616c8b2700721cec39281b3069a01c429181090276034c0c68145120e190c2ec81db1792206c40683dd0ec61f5c10091c703b2188415983b384c216321c6c4471d610ace32185d914762bdc5178a5d14ee251a100c2d9164e00e4038852303661f8c1a681090276034c0c68145120e190c2ec81db1792206c40683dd05760e541c38201167e0c3c0a782b304c2344457b89d88567190c2ec8a3b07662bda100c6430bb2216411c81d901da28ec130820083670b64593803900e2051429181090276034c0ed8bc907ba0acc1048b9303661b8c3b0841d0b422eea0d9c2d9164e00e403883dd1792042429181db056608245c987250576190c09d80d3031a05142ec801f01664e0440d880d0fe61d8c3cf8f4903b2188411c8b3f061a053c0b6891107460e3450b89dd0c9623c44798edb10be2c7c0d98a74871b200445284ff14750ace16c8b2700e200e429181090276034c0c68145120e190c2ec8eef0fbe21645918a1713b1051629181090276034c0c681db17920f743768137028a0d843f7849509262cfc2698f2d0eea0aec8568395070e) (ReplayFast.packedGroup 6 0xe41b5813705b22c9c1ee83af10221e649e181310c4a17bc585864d11e6022c1ca80e7017104de3cc841311ca05a494f85d50a662342098c3af07ba069c1659221121e0c2496f86d681cf3f7c3878f0713d102e6167839527860f7404f8fdf0e1e0aec6008f071f5a4fb499e409f882605a494f92d881170b64593803906d60ebc9e1808b10221e643218fb125164b7c1b4868d08221f245fe87f3116a1754299823881170dac1d7879907ba172c5b88fdf168e004460040718012291c52c8a2d1356011643089f280570ef432688f31186217c0158179017222dc5ca403985b22c9c0228071101a042401c800907ba190c312808b17260aec392873b213204dc04f83bd06da039c3cf80ff03b604c2073c6ef0fe61dac2ec809101cd027e16c8b2707ba01c40458045172600e408487250c4a06b440d880d03b62a0407980a102621d9c07f8361013e1e7c38140ff8c4a03fc05a4131950200249d2864a81ff23c476d8b1f09f2293205ac64d11e23b6c58f8a66813f00e416c8b27008a022c0ed8a8107ba01c45c9873b026e1c9408482bb0c4a206c4068f490fe616d432588f11db6027c27c8a4d14520f143b6409f80720b6459383dd00e2022c0228b930e7606b4004862503b62a0409b810905763d243f985b50c9623cc42f899f0c86176421c876b101a206c07980a1030a4264392874f0236070c1548201016a023452a8219013e19d407f8497026602c207fc64b11e2232427a84f100a6108c07f884d12161b346598ec7195e4182050d29d2356058c9fe87e6811701140ed803905b22c9c0228071035a02841b68109138204dc7f0820b050a0f741ca83870e420e740d38cd9061646f4377808b05060024406864301e64e440b692e5100e10dc3cf820f027613dc29481310bb209849de420f8012190c04881390bb209842588a4a814301140ed8039001201c41de86251036203407980a1069a0d849d28a870c95080e14287210fae3ed45d48685225d058e32688f111e63b6c42f8afd0366267a050c039008a01c416c8b27050a00240d680f301420e1c1ca881b101a04241ee87650eba3f84970830b1f624a2c8de92e50cce10dc09283410e060ac43cf877509ee14a409c87d506be04c2092c3bd0012189416c8b2707ba246c3f985b50c9623c44798edb10be2bf44cf8a4b09f206ca050c2d9164e06b408487970f2204dc050872117521b6495340f38012296a038c2d9164e011401c80710012155418c8aac817b1f1409d407185b22c9c022807103b600e45c984ed0c4a1c941de864d010723cc47a885f123205e452588b70eb501c616c8b27070e0e5402281090072190c038836d017a1d74185808303b603b43a240c984564c4c29640bd83c21054410407185b22c9c14182850072128c1ce8387072a01140848009034e190c05e80c906c201c432081db0e8a12f4335861f0acd01c602280c906d600e403840c9807202f41c3839505b22c9c084808303b625543a240bd85b22c9c20a808383c201c631281db1799011616c8b2707ba069c0228071010609f45e9870d1271020e01c800905b22c9c038881b14b6188c0228377101a2fc41de864d11e23b6c0be8afd05de299a038c039008a0db400482d9164e0f74321853100e2020c13e82031dee3b64936916319461bc4137822d191a1f8447e83ef0e4d020e03880390012189432181b9008a0db416c8b2707ba02f49368083044e032440880d302164e640fb40d387ba0aec425874504b6129c18640c9808a0db403880390372189405e8083044e0b6459383dd24da190c29880c9021640149cc802b01722e1c11081f681930b6459383dd017a189432182c1104e0972041c04500720b6459383bd0c9a23c476d80c906da212c1148083148a1f3454a40bd80e200e431286430a6206e4022836d05b22c9c1ca838705060a1406982271fc20c2c10582690e3a03cc05e8c931022405c0fb40f3a37203cc7e7896313ea491c4d640bd85b22c9c1428039008a0db40dc80090c4a034c7f0807104b609a41c3839506160a0c32182bf0e861af43f985b50bb2193c04488f3202e02f2069c2d9164e0a1401c8913077a19344788edb0193105401c800914b62bf40b181dd0ac901c601c804506da0b6459383dd034e0494038827d040612ec47e820f0e4e032401b810d281501c601c8009008a06e4321853101a61bc43f5807081a7086c16c8b27008a0db410480390012034c107909f0c8614c40dc827704ea46f415c888f091e2b7452d871f16963f6c51f421b80720b6459381a707ba002402281b90c8614c4092836d01a6083c104909f0c4a086c378801f04bb2084110c039037200240d381dd07a2296c0158b4b017225ea10dc0090c8609dc07391bd0f3e223c2478130841f0b6459381a707ba00e400480450c86049416082bb109608ac413820f0e8a327c4bc8a6b26e207da107c2d9164e002492f87250c8614c40dc836d0486446407386f1105609742ec82c7061a386472b8ced1cca197c23e40e784ee1fcc8de8a1c81a70b6459381a707ba00e402286430a6204941b68387073a0a143ae8fe10416034c7ef82f11721034e16c8b27008a0db41048285034e0f7401c8009024a3f8410589a305061d740738ced01a6256c4af895d03ba204405c85b712f504961b682090f2e1e4433987fd024a)) (q (ReplayFast.packedGroup 6 0x21614181db02120db41b0879907ba29ac0e980eb142a04ec2a0816105c2080c2ea83ca80e300e4015806f05b22c9c40d879900e204247e88c5326e501c601c802b00de0ef400482d9164e20343cc83dd010a076c079862301160b2c2cc8ab9244201c43818a6f03b210dc3cf85f3012e005c14189fd01621c945d48be9026603fc05a86e327a2192c27c85b9146d025e465875d16d101c604582cb05b22c9c910802b06ee00e455c806f010a076c0798623077a1e641ee81a700e2005c14189fd05760cfc3b3876b1ed216d42ea90070c96007c09d88f3126e02cc42f83a3036226ba038c8cb0eba0aec160833f00e1022e037802b007202140ed80f300120b64593881b101a1e641ee808b06221bbc04b81d90be2179c04f88030ad61f2420d852901224c4c84c8492813f188c1de87990b6a1754325939511e223cc0a78edb10be05f476789ae812f0b64593802b0116270437780390f320c44037808503b603cc31183bd001220341ee8c9f10fe027c07582bb058201a439287390332058418690f104b619cc09d930309ee1e7c05a408b80de00ac01c808503b603cc31183bd05b22c9c40d880d0f320f7405083870eca0492042c0390056206c32180970056206c037800914b6188c1de880d0c862fc40fb8a670c9a039c56640838012296c31183bd17e206cc4f24071a70e2ea2037c02b05b22c9c01c86190f320f740d3806f06c20db4038810901160734041910b03b21a842f885f5046e1fbc2b7877705da41a489787d72605020e0d383dd0f320db41b0810901160734291820125460e749ba8daf094e08dc09d81d30fde020c260855c81071864a0b942101061352038c06f00720b64593802b10361e643218071177e3f7c3f7883880e301bc01c82d9164e00ac40d83dd0c8601c40ec81f70be21fbc4be407185b22c9c015881b00721e64037836106da0f74951807126e6059c804937480e31fbc037c02b05b22c9c01c879900e20c4405c80c90212030400f890701a6442c09b8085045601ba069c10913821bbc1bb879907ba21fc04f82bb00d206642a081610a46069c186825b0276074c998409f8f320e1c5f1830b2606129c04f40c985b22c9c01c879900e20c44098807105b22c9c015881b00720f740d3864303ee0edc7e9879b072a32fa04fc8f704e901c601582d9164e00e430c881b101a1e641ee81a70c8601c40848523013e061406481d90be2034c3bb9417270a101c7f082c10e4a2ea41679303197e0e8c0a2862509fe1b9c5138947148505163e9814481a70b64593802b0c8600e4038810907ba1e6404f81850192442c350823703b217c429180d30e22496c4f4932881a717cc11c93f72249032616c8b270072190c015807107ba1e64084809f030a2034045852310fe4a8c1c387651fc24f0c945830b12362cfc16186a123aa2f0c0348e33111e2762038c81b00e2025e53d81f6810714fc92d40718c321e641ee81f702ce40fc3fa8853061a4a8c59f81c2805706e401581e103b601c4311820909da025c1de923f0c9a1c94041409780721e6410d8311037200ac0ed800905b22c9c08482090e8a062c64f80eb07ba0ef432081e100e2188c32184ed0c9a23cc42f88c302f2292c45b84b507f2025c2b88161094e28540648198812f04240c587450f320f742ea852d027602140698387012d086e0dc82d9164e00e43cc802b03b60424104874500121c7c1de864103c201c4311864309da2b6c32688f310be230c0bc8a4b116e2e5425a80b307f2086c2b892552842058411088bf13a2103c15880b0844304241ee92a3142a47543b284910a59086e2ea852d1cd1083e77a88f2837306e43f681b90fae00e401582d9164e0424104874501162b6c0dc87ef041e0d843cc883923aa48fc9c38c4f082229049de882d0dee1aac34d420f880e14842454209955e00aa100c61905d60be44248b3f0c5615ca0e6c619082605a453581c3a5a615ca0d9c64d11e23b6c0d98afc83730b6459380390056022c084879907ba190c04f81850a2a1d142c18c9f037219043fc83dd0f32042404f808b0c32069c0e1801710ee15040b08839070e4cc4605857321e21564069813a8387480c7898a1f189e202498141b985b22c9c95183870eca4f0c60091d500d22db20c2c10905962ae49108137839a005a04fc619082605a4465875d013e15cc29f80788117172c5b8818c8057022c00481b914b6188c015808b03720ef40048a5b0c46193447d883703ba28cc43480e78072314c96d8009077a1e6416c8b2707ba3f4c7e8929f2732160c9278b1d14cd022e01c82d9164e022c81f80e702632b2c7ef40e78c860b6459380390116306429980e706da4a3400f816718a607741db86190f32069c5568641247e160c998873f061e17e49598b3f09a9039e81f928d03ba1e643b78fd31fbe038e2c188208117190c0fb80390f320b6459383af06d606140988039075e0b64593836b030a190c09b80b914b6188c04588110c321e6407180e7072a17c42f9870f1e0e3c4499980b30bde2c2c4bd864d0b6a16e4479856b12d2101c57f89a6830b0b3443b40e7826e0f747ef80e310fe22d2071c1370f320f740d38a1f0f560c2c184871b05fe0a0c071801726663c4c2f98743116a475410440b98f320f740d3863f0b962d4c41c801f1fbe2e647cb408b8c86) (q (ReplayFast.packedGroup 6 0x190c0f9809d901a02740ed8a33161626bc53381090aee034c0d893a50212022c06981b10b7202f4015857713ee04242918a2314820ddc39681b9158e27920d8c3c502ea481c1aa872513ca48cc51140bd82120f742918b9d04fa036444881f50f021cec05e82ba813b203451981db013a19c4501416196fe27da04ec02b0116148c2bb8a0f0dde2c2c8a18725013a27ec51a83cd240e16e49d38b31144d027650183c114ce2c2c0458577240e16e49d28b311481022e022881101150116533808b013a05840f3808b008a292c31481b1041e26ba0d8c3d30c5209f499088f115f2298a0b0c81b011728cc04581278056284a045c1af008a0e9404581b12865022e4068a671466027401580450c5200240d781611416291c04583a50406228447892670c960d542dc812682c300240b08a5a840704c497d834d02d1058602284f902c10736317813102d202d43d341618c120f3c3fb86290346073204ec045013a05820e6c64d10d61264478889b1dc216147664161949a0bcc502409d808a162c5014045939607844e581db0c8607cc015809d02c2284c51980090406084c4d58a59008a0732109c203149626bc311820f94c62b144fb420382120f74541827d0576087c10187450c4a06c40bb864d063e23ec41b8a230f02082632389e484072e74392820882c302745968161146507fe2868b7a82c32a0c31281b114060e945bd409d8056080c509810902c21cf404e874515ca28cc0bb821f063e288a0b0c213146607fc1078a6702c227da0ffca83134226c40ff82ee84272e742798725146608265418209041f13e45254209a78e299a101c80d04062204525420391e23b6c5018b7314cd080632089d083ff13e44d440fb89fe141459240f989d603ec07c889b106216143bd853a83eb1c5444881b901b245a205cc7a30171074e3768a48830b19b40c2417f801605fa0b3c36702cd07360048a46838716d44ca41b9941e14920d9cbf1017506c627680ba81a3034450641af877a02ea0d6c14b05ad06663ba888483230dd40b7418b848608c20c2c66f032105fe0078b58805300a40ff41578756181c0ab817d8c52083c32541799e5a250a0b4c62702d104de1e183a7252650cc09b88a082d30f141f4416787be1edc85e416390ba217c09b93ee82c3182c1774145879a26da09bcee11db62c32050c4fb069e2284050883282633b8476d8b010c6904ae1aa892a812f0d3c04b412583f6085a086c57f1be5041e3e592f718ad041628c860b025503fe6f98e650afa3972079ce091d7e15f475740e78056066c30640e38e6a1cac4bf40d393fe3b4c27d40c1a14206fc24840b997ba27fa05ac3a71ad102868108758813f18141f5409782fe1d7a042cf2d047e1aec249407583560e7a037c303054d00ae04282d9164e025c015864300de0d740f983d704fa069430d406f812e02141da82d9164e09f4015864300ea01bc8fb84e700120ef405085db10a200244e289bd0172027a037c08505b22c9c04b802b016a01bc1de84ed0c4a19344788ee10012296c4e58c25144502d632180751041028632180750141027e4e68ae11375025e015864303ea01d604282d906322c9a037c7f907be41341da80d900de0e2403a406f876a09f406c8083141a0a8c06d806f002d021604b880d14ce021404f80b514f600ac4e5836105960b6459383d7213a217452589f7170226ba05ac085001200ac462409f812e2034533808500122cac9d282d9164e0214004802b1556192c4788edb13960f3c7718a7902ee1e7c3818850810b025c406809f012e02143cc80b50b6a0b64593802b1396296c42885b906c216640608a40816b025c321802b103602144938aa916a6053c53386271616290408280b481831bb428f87f30f6226345e887748173270c2db89c4810b025c584809f05b22c9c40d802b0c86272c5198a530b762904a18808512c9027e04b86430056206c5798097101a025c58482d9164e00ac40d86250c9623c44e58a67013e272c4fb8a3314ce288c1d3850b130502160f980831622035c80b8107010902d64fb83ad135d028601581f2812f00ac04b80a101e6188c1de8a63139627dc5198a4b074e0f0c2868dcc8143298c04b802b01e6272c31182d9164e0f4c52580b916c1025e04b8643005602d449380c10141032624e8c288183298c4fb8a3314a60e9c3038505286502d60508097016a296c0f382d9164e0f4c05c88f116ce4e942dc8c19148102e61b58ee1184a288c1658811129502d604b80a110224a345318a5314ce181c44940a18056272a04bc02b0c86025c0f9409f87ae0b2c5cb409794c6204401589cb14ce2c2c449408b8012286c52340858a420c52041c2830206127c06380b080e314846fb406f820e27a201cc6510e8500ae01582d9164e00e403780090c8601c42aa81ad06322082038c319034e09f43cc83dd0c8601c4085810d0106235c0fb8a992815020e086810b03ee2a649cc40718632069c13e83dd0c860aec16086c100e20db41b791c7035e1d147a9407180120c6432181f7176e038c7e9406f85b22c9c01583190072190c60e870903ed00ae038836d06c200e4015806f077a002416c8b27103620343cc83dd010604240ed80f30c4602840b1828309ee021488581d90be2080c04580eb0d4204ec04384f90cf9022e0b4821326e9) (ReplayFast.packedGroup 6 0x7844ce407180e2042406986270c16192c4788edb12ca288c92489ff0fd227da03cca3314460d3c0ba407180e2034c084860b0c4e192c479885f17b602cc1b2804507ae001432189650efa492452589f7014209f411087170cde1eec11a807901b7132c1a340d3800a26ba05ac27d07620ba411a8c5901432bb40504097812e2692050c1f1034e0f5c13e83b11e420e8406f80cd05a23f7c14e8016812f0f141d28005008a21b40b492070f3e0d344c787250f4901c600293728013054c002c02b142601c408d8b51012e04243138005144613ec4508edb243a1e7c03880d3074a0d3c4a38725114e227c7708a5b00120b241e280a10fee0114326864f0bc22c242da88990a7a086c13c865313960f7431f93590b5240849a94005800a025c08483c50c4e01c408d89f7252622844538ee11db6227c90e8b5100e204243cf86270c9a193c58485b5016a296c329885b139502d603881090676292c05087bf02cd025e55280a0800b01141eb80a10212189c038811b04fa22cc00281af036619344789321012e206c4de40a1824e028453183a51dae0422050ca63146604240388eed11d9025e1e2804504fa0ee408d81a507ae028408388cd0e4a4cac7868097257208cc11a800d1e32036c49940a184062b0a04bc27d07ae2f547868235100a487c14f407192ca01c40ed89ca80e302d404b810912ca00ac04580d7008a04ac03885231166086c0cd8a1314b627dc52085cb09fe039c050814481cf090c09240718256042405a83c5012e189c4b2802b0116011407385dd1426298c52d83a500e203ec5ae880b0e5603bc4fb89470e662fea073c12b016a025c084862712ca00ac045804516c6284452c83a5026201c45108a4102f6039a095c9650116042405a812b008a2c2453188b3026e27da0a2c9e50372288a098c3c50c4e0d3c285894711524daa095cb0916c5025e4b2812b1396259404e81090116187406b8045004a0f3c04b80b5108a059412d8a410b72298c4fb8513174102d64b281e71465025e4b281090116187401581e7008a00945848a33108a0f5c04b819b028a02d204bc86500aa025a05ac3cf13e202d4098818e828b011427781cd11e1039e27f8f26811b02340e94045940604243ff804501ce07844b240fd83fe26ba022c1090ffe039c07e810902be06b4022862703ba25944d7860b032219340b0822d1662051452041dd83ba042407380fd16e624fc42f81ff906a294a0eec15f135d06b61e682d912ae269439a8b730116182c4669207127e051427b85b510be289c9f18bdb029e2a6c3894045804a01144b24191874a0f346e5415f82121ffc0af4167843629020afc0e703ba0424073816703b61fa40af416781ce04ac4b2415f929e2dfc4ab40e79396039c5014153804a26c2084c02514cd01c606b852100e1039e5908025824e203401280e7046d00960128230820f141c17140e7804a2c2c4d78a631eee0422012c80d0049025e1dc819116910096012808b01ae08dc1d280e703b609744e58a6314b6189411683c3012e2aec5118a030f8227941f38355114e120c44f80ef0c9e1ccc2dc825b1481039e01281db046e0e944e5822d161250ca012c80d12ca00945748641046e06943fc89f714c60a3c52580e702a625945748025046e298c07389f7051e292c30e851907c20e940d282d90ff2188c0af8a03020e059c51182c9077e0d3c27d8bc5175a22842ef85e10b6a16e444c8a4104f2101c605856b035a06dc1d04167820e190c3db820122621c946278411042e1c14345875b160624742da883710d21fca0afc965046e0ab453140e795d208dc58480e714b61ed455e82ad140616cc1a6834f0646288a073cae91612294c11b802513ee0a3c525861d0a3219041d281a50ff215dc31184ef0b6e14e40738dcd11e22eb4501837d06fe0efc1aa889b1446279424b81670c060b4c168854882a7296c3da8f970b962af43b4849d093e41c435f8ab4804b20344b281ff0fd2188c0128ae9046e298c0a982ad02be280a0a9ca630a320e940d78b7b178a193450183bf11f6288c41b8153041107fe40682d915d200944b282370fd2188c0ff83a5161217bc5bd8239140507fe9d283a51656298c5258bc5175a07fc1df83551406288c0a989e484bb1ed431e81a50ff214f47cb85cb0b52127424f8769156a3d0435f937f1241096e2908aa0842f041c10b81b5126a302c2fc8533272d057e1f086411df6236454c815f1fbe22d41bd887e84730f843fc83b91df6064613e8911032108de4088a3280e301c424f92c70b92101c25b8a5517ce3d020b2cb4902ca1cca118c81126e508b62828a628457491c4fb42278966445a110c27d07623c841c48aa284371bb428f872d080e175425b848b00c22d0c6fb8c4b25f1085e99992370baa5082109cdc11b7215ec6da420f80ba0652101c5190a1e2a9a0fac4d3217506c60968d848257049c05ec1db013a02f458589af14c63b4447d883710f2042627d83a91446280c3e08208817b076c0f0809d1466298c5338b0b16c5027640d8127101a28cc04e80bd0116042445980d70056148c53389cb13ee21140d881b913ca04ac0fd8645042d06e645986ef04520d9c1378ae3163226e2095c1b913ca07ec881812a83630e943118203114223c4323864b13ca16e440a8a408213272c5908a02817b))))) (q (q (q (ReplayFast.packedGroup 6 0x277c15040f98f1e00aa072c49302ea2902068c48f02ca290205cc3b70cc501d603a91468117129404b4083810606fc07c808b092a02e41158be481730cb40df80830116124c0a880b90b3e169424a806901f208fc120821701a205847fe8f471e8a064c07281e903da005412c836d02ee04ec82d80eb030e22e440c812b1e7e12a47838fc6830f328c15e88251dd105de15a823b055e20641d083bb05421ab434a87191f8e1bec25440e5865a01a40b0819301a206fc041808b092602e42d385a5092a03e40728615081212a424e86730fc6201a072c1bf0106022c24980b902c20cb403481931f1e3d1406885a501f208fc12c824101ca412400a861724b212a41c1812a81cb03940de93d3037612a415e8bb282c30cb405c808b010606fc24a84930b4a167c0a880d1012e102c30a905b0d5a431c92840d1865a06fc041808b0926054405c859f0b4a125403480f90482025c205840920b603440c392511fbe2dda068c32d02a2169c2d28069047e09047a3819301a21874254849d0ce61f8c3c440d181a23e3c67680da81a303444fc4151834e3ff4935412b89461bfc5fa40d1855e07cc1fa93a30741022e04181bf0442408401280b9011604ac1968083042e0d340f180d10992073c0f28a191486256451c8a27079233b43078b5481a3085c10f8177069a1e7c06883211116250452183c9227503461968a1881170cb403482170172087c0bb80d10f3e054454f808b162505461a68321111a219c4df83c70c66072a095c32d00d202e409587d701a104ae01281df134d03e60418217017206fc196806925a21b1c36286c102ea034431f85a90a6e14f41fb80f903be078c0e78a191486289c4ac89a714720efc0d0860f0256206451f412b8c621fdc39592010a1224fc7568dbd09d2208a068c193029216a431b80f8810702e4196806904be471c33380831562179c31b863f113a3ff47a290070d9e03441fb895302a2107a068c3f706e1020e196806904be4a6c86e80b9219641c48e38699042e06fc2f481490326020c04d80d103c20dc2041c32d00d205240c980b90a7a097c8e386670d3243740df89450d9e49440958083083d034604c809b005e00d406881e103c6135c0b0892d0eea03ea115c409012d08868108174842f203c01240b9a132085c0df8221092608ac196821f02ee0d3450c8a430172296a115c1bf0442124c10b880f01f10886196825f23aa065c979821b83c6009210bc1bf065a10e40ba825f05c10826049809b00c2122a101cff9049a2432100c523012d063e03390ac82fb39142be8dec82f713f486b417582ea05f40bd818f1a7107fe89b8e1c83bb0aec4f782be83b739f43aa8e8283a739e43a98e7a839b26cc90c89e683871ef47ee4109895e400c45881088373458c8ae41b387724d0a0d7c11b120233b20d6ce8f035a3a5c3ab8e94835b3a3c0d687551d2506b63a98e8e83472994500858b1391063638b818c832306446808d9d048e36620c8c19119f6092467c419184aa093a0c7c17d088a35220c6c4091fd905fe70c93e71eb234520bec17502f6116c2218d3a82f7117c22e838c82eb2a5c9bc846108963aa20a8c15103e505a61a98351141105960b28ad90d122cf20b3c06b2499059656c816508a610ec69d41659a6a111c74e41638a7a15140b841618e9e20820afc2ff1745055e33392a88297052c1d040399ea600e20aac39900aa0c1a0a9ca73050e005a0a8c3b71241053e0678096828b136404b4137870a47ba09ac0d90e2a148c26c413189023e72095c25f17d500160028134825300144574127800a16fa092c0050b850426002851a820f00142de4105800a171207ec005166503ee0028a5e81f3001451e40e7800a2b5a06dc00512c1034e6468429091502f60028aea8177042c95240b5814a04a498d40a18162295204ed12f0581025e00280ba811b0e0c8a9408ba3c218d203cca8b038601e449284531d4501e622f93c080e3346472381231abd01160908d9e80571ec44674025800a2982004c43900fd00160158a1301a601c4004808b00f2148c04e860b034216d4022802514ce296c31380050a9602349f1814f02aa0544963817f1482063427f89cb01421932046c02514ce189c305804510be058c45189cb1652078451184fb14650016022808b013a296c0128a670c4e001452980fd0b76058c52089cb011a063203cc60b14c60094533889316c621e44e540718012042403880d312ca01e43f4822a80f325942da85770b724e94520840700f2298c39686ed0a3e122c030822b215a40ca03cc60b0c4e0014022864315be041428c89f71466193443a88f111e6272c76d885f034e27fc9f18a23029e02d41b28c0b0f1a1f2c06d40718212034c525877d12c900260228071012e02f400487f70c4e034c0d0860b0756192c478807901ce0f24164920711321c9413c8b931395039e0f089ba801301c404b80bd00120eac3058025144a27340f08625146a30b459a40bd8212034c31481a30c160eac0ab817d0c9605540a880a1814223c204bc0710212189c04b860b0c96011431381a10c1623c4479885f106a4f8c0aa81510142272c05e8b2914b5028676d8ee10fee498431a888701f229e204bc071012e039c00280a081cf011404b81090c4e00141b292fb11e22c2c32540978212001458580968143) (ReplayFast.packedGroup 6 0x2ddc06d8081002d02fe01280970d3a010402a90210d3e001c02880bf056e0ac4036810100aa30f496789cf16310406363806d086e052c34e80411f8e0154810846302021d3c34f800700a202fc15b802d0216136c25480cf12c9042e260849d093e04ec3a18b47102e07ba080c0550d3a010434f926b2042001c02880bf056e0ac423186c7005a0444080813b01b6258c7e3814b103e07640f7810b18460872080c0970222015434e80410d3e49ac810800700a202fc15b82b10d8e01b4203815f0202053c2f8814b029a03ec16a8b68829f13042688186820301b406781008223015434e80410d3e49ac8108073000e014411480bf0736025c088905b0b3e2f82088d021000e014423186c7005a04ec080c0db1032258a05fc4630d8e00b40368775022603ec4b18fc70276053c04b80ab822613040de4051800e010481084630d3e014415c80ab0eea044c07d8963017e014434e80410d3e01b4039805524d640842328463057208a40558775055e056c8de91970d8e19cc21b8111056a4c9416a81130a8607e40a581e903da416c0808ad10f160c045088a3105ce2882089cfcf0396074a080c5a7227a04040b74111802a04445a7877081571b1c84f815b237a133c02882af056a001c02a804124d61a743638177015617c40898101043a0a645494101859a0bfc91540ab899e12fc0208055095202fc4b24081886e052c254405182b646f4039825900aa010493590210d8e1a7479b8051020205cc25f81a120b2020431f8bcb0c06100c10e408180aa010493590210342056c8de8173097e01440808f370d8e46ec05580810532316438a8bd505d2150c1ed860302962082040c07300aa01049359021237a12fc82c8f37000e118c21c825904861b1c016869f16320b648c983db01021b1c920925a81031b1c82081a31e6e0c4c0b28357112a2104040811683431b1c84f41738d3a40840ad91bd00a2040423184650d8e427c79b86c700da42d455f906b09b616b424e820482033cdc23286c7213e1ef462f40519e6e1b1c0288189213d0146020926b02b63cdc0288173066642a48de800700aa4084231846500e60964036869f002e02ac548810116320c043f941778b3e16943564101814a3bec14983b1218e185406d810103e505ce020869d00aa050477580ab15220bfc0b9821c822749ac0368017017e02b406d814b0c05001e003809681d30a645484051856a0ce479b400780aa010493586c7005a4084231800719da046c232807300da03a430e805101720edc0128015015607040ef810b14fe0ad479b93630955014607480412042101c34e8007043a01448a38efa82170edc17f81c081d3015434e804124d61b1c016902108c6001c676811b00da03a458c80251f8e052c0858603086e127424f8f6b0ce6005c08981d5039e265c15782fe82170154020902108c61a74363802d000e00947e3814b19da17e408584a9213d042e0748b1900821b1c016902108c6001c676807304b201b400b817703aa073c08584371e6e16748c94177804a046c40e81ee822f347c69187551a4d03a602a804124d6408434e86c7005a118c039800719da046c0368051002a02ac05680e9157e316414c878707424e8c7f181ee81d3118c676811b00da03a40eb814b03e103a63568603177218541d881f680a31b1c016846319da046c232806d002e014408881130ee20ae403fc96b169d0146231909f19d9001e08d804124d61b1c036869d00aa001c0528017012e0144667807f20b620a421b407f8a8a151c0c785e280a3010400380970982134c03680a5002e046c363869d01c22e6c58c8fa500c60094915814d03be063c2a3866118b9001e020902108c6119421c807304861b1c016806d0d3e0d8c0df800700a2025a003d02101d2015403f8041237a1304268902108c601cc363802d08ca001c6f9836304b201b408b817701962d0c9cc84a90f96296c2bf8e6e82ef009440e81a0822f010493580550d3a001c8de806d022d01fe039804124d60154363802d2042118c23283630d3e06fc03f8439048601b42f385f302b646f421b857720b20494470890b00a239a473786a520510146028812102ed072e7e787550eae39fa0dfcda91a460484733414b8d8e01b45604117843a0a9414b829101c21b1c03681170342416c9d1814a837b1dd407d84370c6e12a20d0c11b0d8e01b408b81ef1fc607620c3c863086d045e08d84370c6e045a0add02101d3101c04b407f89a6025a003c07300821a74363802d2042118c23283630872090c036869f000e347c6918051083e152c08288e112161b543a787550eae349c69286f905361c72028c4d301d23492003c07304b2010493580550d8e00b4810846308ca0d8c08d843904861a7c0038e671b4a011c0288dd5214620fc4208f6d1216041409286d50a96154c2bb91bd194639b426884c11f9e0e6c857400780e60964020869d0d8e00b4810846308ca0d8c08d8439048601b434f81211b5201446c3801d02ee107c2a5810511ba238c47088551086242c03f86d5000e1d5c0ad87371b5505de2698dab01d31d5c36a89091eda468c09240459c8e011468c4051836a40e40288407178203a20bac53d20e2180a071c0e30e5e260203cc079092a29020b2ce4b1c8e1d5472741618bf21514108801682a32b9c81383788257)) (q (ReplayFast.packedGroup 6 0x1e8470c41d78002386c07d8e1702b638740888e15166e033c0a88e1909720aac5ff81f303ae296a0f9c6371f2d075e0008e1b01f6385c0888e15006a054470c81d703e503ee07d80610002386c8768f7d23ce435c70e86670346080c70a8ab70b6103ee86b82051c3224f471080610002386c33386b91c3a068c70a803514e2106c70f875101f6148c04a4203840a38640008e1b0346080a102c0011c3602bc07b8e150a9a38720ebc5770002075c70d41f991d2250a0f1c57d1f22379a071c6a701c502f6189833f0179038e092911b038103462a78b751e36041204cc3311bcd02460028e2480031fac70e80990002121468784771c2a11ac70b804d0122008433d8597012e20f425281f8817b40f47054091813200042428090816b1be40f140018cb602643f580011c2e11cc05a80d104ee02f2068c2091c2a02640008e1708e6343c01087eb1c3a386406889051e5e022c7a640d18fd638741048e150cf602d404c87eb1c3a1f748ce86a51c4902d604c80011c2e11cc048cd0f0fd6387412b82048003082470a8e190fd61084068820b1b0a000404882151ab902463f58e1d0d5e142407180da8003016c3f58e1d0d4e02641218091011e084448289031e5e1d2c8018d5d014a005c00084e11c424cdc33f82a90446382a000d0031aba090c1558bff0002015c02c85271e9a379c7058e1f094a051c05a900507720a5454883a103aa065a108c2430fd650f470e420b8ba20262104c0990fd6387423f8d0f0fde384c13b82570179026604c87eb041209c44a18e1d1a1e03e470c8659017908263f58e1d0132343c0b290211c2d026604c82058fde384a101cbcf1c29026604c802483e750b46f34099869a07cc3f58e1d02d6054c70a8e17006a018404c902104dd07e679781c283ef06d497241f5801610720f9c6591c31030e08081bd1c3a030c70a41f1841201e20f3cb3f221a245479841e38d7a4072046c38f261a0232078c61301e107866b28d5b0afa35820ebc57d22020d2470b407d887201f20e9c4390da1049621c8124839710e41fe41c788720ffa0e1c4390801041e21c8106820b10e408241c1887210920dfc4390da906f622b8a408363116452041a388aa290203bc077148106862818a40830f140452041858a2e29020b9c453148105ae2288a4082d311745204165889a29020afc44b1481056e2248a4082ab111c5204153888a29020a8c443148104c62208a40822310f4520410988762902080c461148103e622f8a4081ef116c52040f588920542076c6a9040503ae228810881d3118408240e3827206c206bc7b9030903561c58154819f1a3c09840c786a605a44eb40c38d1e2a2205fcda71b46363a057c44f148100f680f853d007902ae7238e4d0eae392a053c7af184d02062c6857d0af637fa039cdf10b1a15fc731405181c6258a020c0410282175c055806b0cba125401f8017010203b48a3861703be3f74039863700a21fca040c041015601ac0a085d70cba125401f8017010215a405387f28157175c054c65d01c9029e00680111ace077c03940818082175c7b4865d10e60392020c1410bae00c44b7805d002e06ac02081c702d60db43cc8f6900e618ec19e8081094e25b492087b9081a2f9433984a10ab9020602e896f06da3da40a08031002e06ac19f836d02823f9c10582ff02a62f5a039c1410386064a020c96f028201041b3807280830504020807383be47e2020c0410f7a077c888404183be175c3f9861700ba0504018801703563f7431b807302e2058c07c84c90f2a109c5f280410ce501ce02e8fdd0c6e175c3f9861712de05040188017076e0c1402887fb04de06ac1178a91050e1642028c7970356109c2cf859117ca01062508602805b03d407b8a8e800f010434e805500da1b1c9358073204200b412c846300a2020479b80070276029c20f80a905220cd406a8297242a2a44168834527463f8c0f98ab7086d02a605380af00aa0104935902108c60144363802d000e04ec0408f37163202a40f383d1050e03aa054c08116321a7402080a700a201548108007083e118c93586c7005a04ec79b806d213214f430880ab002e030c05480bf03e63f1c30140ab8312442a053c055008249ac810846300a21b1c01680070276020479b806d0d3e035c06c80cf09a6134458c80ab014e0f440638545086d031e363806d01d2416a057c055008249ac810846300a21a74363802d000e04ec0408f3700da19cc057809701ae036406380cf09a22c6414485470c060f44074c14b0cca10da057c6c72042118c028802d000e04ec260828c800f1b1c34e80410d3e49ac02a902108c6001c080814f00da014406d8fc7029611940408f370216107c08886fb0ce610dc251815d0f8602bc3c9923d01d20872088c1110c05053e3ba811312c5042e7e38437021619cc24e84a9002e0a1c0fa858e821705743e1877f247a127c4c8410181021b1c08587470d8e042c00380db01020402085c10b000e036c0a5869d00823f1c02a926b2042118c0408f3700a21b1c036849d0df21c0492b84db086e151430882a516862c641e881ee8217001c06d814b0d3a01047e3926b01021b1c036841f0216495c088c53d086d042e3a3810190261d3205fc14b03e50206003804100aa40842318051017e025c363802d00da134c25f84cf0276) (q (ReplayFast.packedGroup 6 0x1342318e1501a21f44711404d9c321f5c0264057848607e2026c04d0a96009c68780011c36012c70e8101008e385c0218de70092440409288e31086015c71182fd02de06d46ae801b024601ea02bc0271a1e000470d8e1d0202010c6f39101024a238448588db12523894352867910de4674029c313048605e2026c0271a1e000470d804b1c3a04040238e170086379c08288dd1e5e3fdc70a84630fae1f8c70e8e230cf2009c68780011c36040404b8f2f1fee385420380fd101e3864712910110321a943bc8a4f14a223fc96881ff0dea1d0a025c0471c2e000470d80271a1e010c6f382ab17fe012c0b481bd0186386470a868f151a00fc25c8e231f261074705854b0aba168c71291010ef21ac418e8127125e1ea2025c0471c2e009c68780011c36119c70a80d12245011e0138d0f0086379c02480011c36057c2be8005024a389446d8f9503821a9c3ed8e1c8087009c68780431c2e000470d804d1c3a00143e98e248087000470d80271a1e014c70a81bd009a38742368e1900d600840318d5d0246010c02b807a80870aac02c8243004e343c0238d93009a387435c804b1c1633245ff806b24e20abc54880530002386c70a81bd033a11b470c80631aba048c257802100fa040c84c857713220264021854b0a9e06dc711806f02dd01f60e7806b01b6025c7b58f3080c7000470d80271a1e014c70a81bd0042018c08288dd1e5e022c0e34063800203ac70d40598002386c0138d0f00a6385403581bd009a38742368e1900b235749268577024a238c42192830242018a02cc1bd02464a0c02bc83f1eda04942bb924c80a7013470e80271a1e000470d805700a6009c687804d1c3a11e470c81230242018c6ae4053804e343c0268e1d08ce385c23c8e1900a6000470d80052506389441d883f0e963db405e84e3024a319c6c94053809a38740138d0f0002386c029805782be467c70b40538486013470e80271a1e119c70b80531c16092c70980570fb6389202bc0271a1e00040028e1a80a7013470e84671c2e009c68780011c363d24048404d804e343c0008e1b0d960134121894304ae3d247098e252142001470b404d80ae016404b807d1206242c3a58053009901f602b8059004e343c0008e1b0202025c20386cb05562ffc8ce81bf0cf219dc7118e1f1f7e131c0bb84bf099e3864857839b03fd01660138d0f0002386c08086cb0d4e1aa43528e171c163894231808304ee3d22029c0271a1e000470d8101080e007400d80531b9d0136470884100ae025c0138d0f0002386c08080591c16049400485772132013470b4059804e343c0008e1b0202101c02584df0b82089403e8dcf05520c4c51581b5004a14740d74057812e12940138d0f0002386c0808e1500ae0164010867b1bf63c540e14059804e343c0008e1b02021b2c121894304ae030470940578d96009c0008d0f1c36040424886a510e63892029d0391ab9009e07d802708d2385c2408e1d0d4e015c0008e1b00a6379c09288db1f2a0162029c0fb004e11a470b84811c3a1a9c02b80531c32000470d80f51711016602b80531c3203ec0e084e309c201646c98e211c160ae47c240eb8a96154481c8dce804f385402b80fb0002386c0138d5d01d6385c083812f01eb03d445e412f80a638640008e1b1712379c271806380c6364a083c00101f6014c70a80271aba03ac2458e17005e04bc3598e0b04c62faa075c05701f6000470d84751c3a19ec07586a51c4a025c09284a511ba3cbc0e5854f1b1903ae07d80b3048611d470e80570002386c6fd80f5121102ce030906e804f3854097805700a6386407d80011c36009c25780b31b26016c04c85511b9e15d412180eb08ea38748018f2f120a06fc6fd81ff0eae1a9470f89751c4903ae70a812f0166364c02d80011c3603ec02b802700a6386425780990aa2373c2ba82431c2e122c13582631c26382c02c86b30382230443e903d16fa239c18982a91202379a04cc099020d02ce0298e19016603ec80980ea825f014c70c80fb023604b40998d931aba03ae075874f09c6385c23a8e1d03fe1d5c70f8217080903ae0298e1901f6138c0758e1708ea387207acf6d0249026678d81c680af014c2bb8d851c3203ec0008e1b00ae385c23a8469031e387470a8e2103fe04a435183291b9e35742f68de7178e440202bc0530aee361400081e31c35014e07d80011c36121c237847b1c3a385c70a81291b9e04e4029857b0afa03d47128de71fce25ba029c0011c3603ec2438e1d0132384c23d8e1508de385c35380531bf6090c5c58e0b0252373c0188bea80a703ec23d8e150002386c2438e1d0252373c018846f1c2e1a9c4818f950382015c02c80531bce382c6c9812f25023e141148ca881eb000470d85770afa03d204cc1390132025a07ac4a71bcd026607d84871c3a11ec70a867b08de385c0008e1b0132090c12f8e0b01ea365204cc4a501f6121c70e846f1c2e1a9c0eb88ad1f2a07cc04c81c100ae01646f3832d1c1502660008e1b0af615f404c8e2483e703ec2378e170002386c0f985770afa46fc6f341f381f6121c70e846f1c2e1a9c0e0805700a6379c47c8d9283af03ec2438e1d08f6385433d80011c36072c455854b0a9e373c71182fd26ad03ee0008e1b01f6385c0ad8e1d02a238643b980011c3603ec70b81d702a2) (ReplayFast.packedGroup 6 0x6ae0eb86bf007105ce1b0830c82d310c4217866703e905960ab90d682bf057c76381011a8d057e07b81691a9d053e1eb81dc800b00140a7415d836e1bca0aac1b703a504f6403815d03250496092815502be04f20aacd1d02b6348a09fc20103a504967388d2102ca397a088c1b11cb639c40de8d22811b0e0c04640f19ae605ac6c0408b811604fc7be408b82222bd400f853d040a07e406d86030116106c544800b01e10446415841704ce106433381fd01c9042610281f9040d029608880a481d303a409280e902aa34cc0848d3882ab03a40aa81731d35000e10285f9247a1bfc00185aa834736e46e287571b8505467ed87550ea63b22088c11101ee068a088c11102a202bc74e41119d42044475441a3814a056c0d18e98833f38fc6ef8e8d1fea3812078c1f901e2036c006819e8343061c0d089628323075c0d58efe82ff05fc0c8811f024233cc674824919d509066dd810119fd08fe6b58e6d024634a20edc1db1cd9054e11f81531d76056c756415381ee054c759423f9d963ad40a88ec2847339ac73d80f71ce502960528e9f1d36054c75140a5814a3a9c21f8eb6814b04240b58eb0804b0294012413182620092076c0ed004902f605e8024846f507c01241e783ce009211ac7f1004903c607880248297052c012404180820092085c10b004908ce798802484634434012418d831a0092117cab7004908b6340802484571f64012422589920092111c639004908867748024843f50fc012421da4b20092108cfc70049082e7f6802484133cd401242058c6e0092101c5c7004907fe2e9802483f7173401241f98c2600920f9c63b004907b640f802483d7205c01241e583ca00920f4c51d0049078e30b802483af185401241d383a6298a0d8c1d71cb206c469041df8cba00920ebc1010346346a0e9c21703a600940f489ae83a700940f68a67264e28ca0b1c24302c5072e32a8024807b009431b803c838f39ec3aa8a068387009430a86b5007107064178024835f06bc38d41bf804a185c0f49296836f206401241af8d161a4c3f941a9804a07a40ef809700ae22cc2c38a628307196c012418180c242b2060c0c1004902a6054802482f3231c012417783d600920b7c12d1c65014e030805d0ad90136029816f009a39520b6c7ed000205b42fb416f80a601340de8d1c82db09141288d1282c701e459f8942800b001469081551cbd053e68f8e6502020014a078e66827f002c87d413d82023982083c1071cc904e66d681211cd9019e0338f6a815b361c0908dd4814b02b40528f34826315143f8412f99da053a095c12b025e4b8c0808ec4825f05a40908dc88257352c6a680f71a8904a608080f71a3d049e6918e6702d239c2092c16902a202bc69740db81b60494658810116ad04960b480f716bd036e06d8b5a820f041c05781a31ccd041e72b80f71cb504162af8078820718b41e28ed5243903f6975872b127503ee6898001128609143f68d1881eb077c01240818fde1f5c039c08100e503ce33d88711f0e3e2c4828f4d0a22074a03ac015001a14f40b1816d076e01d2076c615218d03ae2598f6e81d303a474f8d3102be3a62074c0e9037a04c475340e99a6e044469e405380a6397a045c6670116004421940e78b521f4c072403d8fa600f206dccab01f2330a068c0f919ee139468440c39bbe362c2728de48183197403c40bd8bae123205ac87321320d0a048ceb91d82056c755408b8cd21044251407d9b4a36840578da680f72074012406383524cea02cc49d0d05015e10b8a6680a734840988e58809b057c0888d1a809726f44da880b1399011e4eb89eb008e2822024c4070baa4bc430c8b38808f07ec00040438256136201bc0f30b1215fc2bd8e00804326140f7401d99e203dc679401b9af233bc0808d7a801335c46bd81a31af100160028d1f02be3972002c15102d23472001c809072100060138d0f0002386c0218de70092007470980051c3a09dc080800306260c5c7058f2d1c2e15f40714003804e343c00e8e13000a387412b80011c3604040218de70092000c004883b107e1d2c7b68ff9024a382c2bb857d2132385a001c0271a1e007470980051c3a000470d81010086379c0248003003600846ae8e15006e15dc2be8e1708c6386402380e90a96328c70f86770eae03b484c8e0a808f012408080370af2095c46d88e310ae210c44b818125060d641ab81211dc900de83a8124800b007470980271a1e010c6f380490002386c3e98e252202001418d8e17008e0494233846d11b6238c70a8e190e96215c42180210e6204fc0c1807b1c16373c09e8123024201b46ae8d93006e2c12023c0011c36009c68780431bce1f4c71280051c2e0074709831b02d206f470c8e152352466c6ae8d93023a4084705826d068e092c5bc80e70a5625ca00ec001004e343c70d801d02021fb470e401d8fda009c687804b1b9e00740238e170086379c02480011c3638740948e1508c63864026910100ae002441f88411eda242c08281bf0aa61d5c0ff8e23016a387a026c0271a1e012c6e7801d008e385c0218de70092000470d812511b6238c42b884324ea014c004404b808e385c0138d0f0086379c0008e1b00963874080804d08c63854010867b00b2440409288dd1e5e022c0e14059809638740008e1b004e343c0238e170202)))) (q (q (ReplayFast.packedGroup 6 0x7040e887d7165d02862fc8545157e2d04050407f840a049c0b080b6806302cc0038243013a122c2048945222e16bc11a8abf12ea01fc0038243013a25145f58003218600c424540b3800e090c04e848b128a000c10a813320c607bc5f58efb00632cfc0e48336800706dc0e9807b016600d412180070062027404d92f317d6024c940847f08120afc02e8ba9189e000c52d80d300e5000e15f84091752001c0eb8243040a16bc00188b503de25d426d80e1167e15b459740d3829e4412059c243000e027401880b30306122a059c24300d900c604e808d0061027609f81e901350236240806d82aa026a018c06d0062023415f82c50d760f5c04e408d842a08cc2fc849d0ce61adc8bd84890382296c7c8807280db1a2c26c86e92301011e0398a5a80632ea462781c2805f14bc0a88d55024233d2013cbab14b61f1c0394025804a3b9a011c001277205f41288d1d0afa342a005cd1d0af634aa003c00b004e102401781b70086001c0f481d7006219cc093849d09b6080c37e82430402101c23284cd03ee04a40f481d709b61c14011840917ca102c11b814b213201b47969139064e12a4085820d1fbe0bdc3f180ef02e6011c5318a672602012a018c00b0d8e009c1218201005e010c0038942804f002c01781b70086001c01386bf0d86109c363842b00622cbc0f480790416090c1fb8ac9042e1f8c0ab8137016602341b88f0d06963e146c28a6314ce1cac0e340b3826e42040e98574813328cc441896480631b1c0184027801600bc104820b036e010c0038c59159e009a018c4731285009e104849d041607a41218183191a034c0138f2d065e1ef40d740278aee07a40c18079094a050c05980190062009c04c85510a9e3762013ce5b004e092471540b3848607a403c81d30125010e23380c9041100ce0e586ac805f090c0598183005e0364021800b03d2090c03c840909a61dd45d4913902c500be005800701b200bc01981d3001607a406c800701be00bc03c84c10812166c121812903ae250c0a5909900da1b1c89c8b85238e008425488b504764b3c0f7402f848607a42348473005e04cc0f840df848602cc06f403383f600ca06fc0d9000e133206cc07b001611c423386b920f6010c00381e903ae090c3748b6f0ce6127432886fd0df21c2c10b80d9029642640369139033a12a43f687b30fbe2d0c94f804714c6252453340d9a0f605b2021c00b03d2075c02180d90d7231643288c2881b3036412180df00c23f0a06fc043001607a40c1807880ab072c0fa404383ae002c0f480df019a090c10084650812119c2608021000e00ce84c894280430814968842917ca09ea003c00b03ae090c02a803308162cfc08c84c1019a001c102842904f5001e1218033167e046406c84d3001604d402183e505d629f42058409000e015409780f9213e04ec77d81b7042e00843a4413b83da1e340f58748825f07a435f82068233090c0198b3f001610240f48127084e10ac08c412783ae19cc62c94288233090c019800b026a010c2058201215a49941218a7d167e3bec1f282f505d6102c0f481d7024e2afc863801707ee053408c81ef039e04ba08cc1d7218e086c09d8f010231049e1218b3f14fa0f94475871503a63bec0f483f103de075467689648067090c0058135008607a40938667084e10ac2f2815d0e0a245401182090bf2127c0c180790066024c8ee8a5525fa086c166814d11d60cac0cb415d83d2082c0c181f8824f090c00581e9024e04d433986970416060c06981f8824f075c093413583d2075c35c84670d2219cc093c49d0ca224541194043801607a41218183024e0574021818b08d204d40e9415d967e158c03c4043824e002c0f4824301b2010c0c68c59047a1b1c0b782be824f090c0ae8183024e002a0aec0612295049e0f48079000e38ca07cc67312d60862005c1830486055404d800b01824084121907b0d720574348816c8017090c09382430402002c263818301f108de12182011285002e00581df040f1dd40d8c11314c5002e81082430402002c34e894280174344005801321d20814810824304022c1c20e81b11f2e441c5a642038d2a08f2086ce65021a39ba093c1b716f103e607c81268403018486c41fd97ca102400f41f9a0de01e2094c12903ef000412882531a4504a600092ff1a3103a624680e8815b02b468240f98252348407c8e6483eb075c5f284370ce6004c24e91e283c310d4009922683bb01ac072410984060422045c079011603920cfc66f15e2029a088c111009a1ae416e40a1826604b405040f781ee362205fcced08d203fc0f0811f017d03de67b81231aa103c66ea811f1b0d02be00d852f25c609042bf811d1a19002600480f101ee02bc6ba415383ae136a00ec11f0242007209cc1391a510546297811f0246340a02fc091036e017a048c1550f09017e0aa81a1006a060c0aa8f6f012e085c0a88577046e08d42d780570136025453180cf083a483c55f87d70486017c783809103ee054c3a88729033d05460c18a5b006e054435e81dc82a3055452d8217006a026c8a481dd1ea605420eec18303ba3ab475d857d1c0d0776531872b00ad0546531818314b600dc3e981510e8644643a487011095054604881530ea20544754857d1c0906f645a87488363127424f8673085a005a01ec2030079) (ReplayFast.packedGroup 6 0x72c57d4145836e05920a1c1cb033d019e0aa8066804b05540124031839600c2075c15501d504fe0e58190827705547b7410982aa0422078c1551df900f6078803c827305fc01e40bf817e00f209bc1b7035504d611f803c826704e401e412f836e06ba04dc09b007904160e5810481cf072c073412d82aa418a016c02d007904ae0aa8c1e815b02b401e40a78396029a020c155008104a60e58174824f05540f84125836e055a01cc1b700710116022803c80e301c401e412383964d02017c02f007904860e584a8821f0554087411f836e2f6208ec1cb10c5046e0e587ac82334b8c01e4115833200f2088c15526ad042e0e5905a820f06dc413410183960e5a07ec15525e503ee0aa914a81f305547c740f783964d3a079c1b7258503be676803c81c7055488b40df82aa41f206cc1cb0efd035e0e585ac81a706dc78440d1823e00f2066c1b70e3503160db87428187047401e40c1824600f205dc1cb0c0502e6284803c816f06dc531407b836e298c036817702aa24c402b406d80f601b2059c1b70dfe1d0a02cc20b00b20822057c155161d02960db89711fae022a051c10314cd02861db90f8813b0e0c10e407d839a01f204dc0f302d501d62fd80748133038c0ad404983d2012204ac1e90389024e0fd92d0811f060c255408d8b3a0782045c48b014902160ff84b68107060c839408183ae194203ec1b713c501de0c187f28073075c01c40658396060c2fd80b717c9014e0aa822680a305540f18061252d00fe0f180b880530814004856d036e025c1fd854503061f5c91e83f300f6029c0eb8429084e085c01f807908161024339805109b61c14014805680a3055400b82871686328c0f781bd232d00fe10280090ada06dc04b83fb00f6085c23488bb0e0a299c014c1550132298a004c1550fda00240c181df01ca00a452d80a5006a025402e8080805305543f680090306077c07280a5006a014c04a401d82aa0452004c1df02aa060c3f6801d00f20024014805700f6296c4a890e90ac247c401f870509a606dc53181a1015e245c4ab403f830606dc0aa8a6303423f6c4cc815f0afe0404702402983061fb4045801da1da00260aa81df001200743c2806122c608cc04b401d8306077c3f6807900ee0db401487d70fc6007c0428fd917ed002610281df00ee0db43f681830bf206dc1fd8083001200742e780c08053060c045401d82aa01ac3c2916302ca0512004c155040a17e40c181df07f606dc2ff860100ee0d9c10b87ed003a025c35684c300f206ac47c817b00fa002402882388013002408f8106803b055410285f903be0fec03587e30fae01dc1b3836d0fda00740dc8094803b060c04581550306030403585eb036e17fc1218217010a130447c843321a23f649588667083a00fc0d98065005e04ac3bc801d011a03dc5318029030a386200ec12b003a03dc5318553034501960aa80510146378406880c2803b04ac00e801b25c60474032408d83060234017812b003a1de400d8e19023a00a4683408d82aa2572042c1d7040a060c29e822f0ed2064455986da80ef077c102818300ee27940cf800280ef05540c187ed0136022a036c15503dd018e0478089002d00c625981950422018a011c0790302122a005d0591e75001e0c180a4800700f408d80030306001c01881e901ca03a4347807b0dba002c013804d03de000c0c18007006207a407280e90d1e1b740eb81b70016009c3f68127019a085c614896b0e92102c0bc81a703e630440118a5b24a22eaa011c5770a920524011402781ca03a41218b3f02d9002e0018183000e00c40f480e5007a046c0db82430fda002c52d8bab00d20214199915b14c6161c02b400b8486001c0c18031000607a407280e9007a1fb436e811b0816009c7a4902f00d2021493289772772002c000825100e2011405d8fba804f001c0c181b70062000c0f480e501d21fb4614821700da25ac3a4802381ca03a41218023004e03141f2406d84862cfc011404d81c2049a01ec1b703a62592018c1b700f6055403686cb0062258c4ab8057034203f2018c1b700da000c3e98183000e01dc531808d007a00c40c18007036e090c001806d0fa601dc531808d044a0134347821f0de61aec07d408d830a296c0ef807f9a8e34f42bd8d36809b060c0018007009900f6121806d007a01ec0c18003000e01fc263811080ff1f4c2d7822502aa03a401d81ef039e33b2018c03101d101b600380030306049201ec1df048606dc0c18003000e03a4072868f0fa61bcc01e93ab007e3bec0ab803100d900f60018183000e039401e806d8006060c0038004806308940e0803b157d000e0c181b7006207cc121806d0136000c861807f03b20f6464383930e8a027497981a7000e1d2404689450916024c203840903621ab42a485af01ae1f5c07c8b2e811b2eac3e9804680ff090c04e806d0136445c20590e70466127400381831852122a036c21b006306dc121803100da000c04e800700fe060c245840714c6074c979820f0a92164c0eb81a514b601cc07f808704463022043c11303961ab46528c5080ff090c0368031000e12243e98047048612cc0e991168063090c04e8007006202340c18bab0fa6439c83882328063060c121806d00f602cc0038243013a122c2048945040a000c018812d010e01fc59f81b70142)) (q (ReplayFast.packedGroup 6 0x140058091003617e429e808d00ee04141db89868017060c0ef800a800b007c0c1821703be00148f8800b80be02a2002c009030e060c002807705f605a42ad801a800700040ef81a503c600340078013002e004420484bf000610ac21481fd00aa02ec06c878300ed000e25f84d3081211a400b8183034a078c00c80150042109c05381fd000619cc05d800b020a1bf403b822d01623d5c037801d056a01d413985fd13a9008600a84371e76049403b83b91df609fc5fc4019897e134c204840b08d2005c0c181a503c6008401f81231e7601da008c1830002077c0068013001e078c1f1807900c2004409680e109862d0c092811d191900460c1807900c2005c11985f9093e00fc00c8c8d178e19bc33380108033060c10b83e3084e029c06b8c590f3e1ef40cd809f11423b6c02b8a790095005e2038095010a01845a18233189608aa009c00d0306077c3f18013080e0254042942111a608ca009c017069a0fb44508edb07c600040c181df00521f5c3f1800f001a085c0098a5b06e2006401180dd09a6049a011c21d21322a7200cc10d036a04440778657031e030408b4017869a0fb44508edb0002060c0ef80290fc600341f183b7207e0db41b08c19024e01442048019045a179400b866f1e5a085c84f813900f9005e1f688a11db6085c001807c801f077c00b800e80330edc0f1812d01c2130459f8101061d005e10b80d30225004e04786052402299a008c79d00ed003e006821703be003c33384090072044a007c183005a06940f186730102127420384690816054c065802100a900360c1800103be0f8c072808b081200340148083026208d407b85af0bf21f2c3dc804d001e04b406584d300c6079c055830d018d003e0c185af0f3e08d42bb8217157e02940c18723001e03446f98e671cca39740278098801f0f8c02b8b8d009500360c1800103be022c203894501ca085c52d800d0f3e1f5c3e5800f0022022407f80bf0026005c0d483ef021d005e04581a5002e1dbc80b922701da0294043401781f205c2009cefb045a066c08180568023060c52d808b01ca251436980be801f1e7c0ef808b080e251407281a509a6003c009805b244e042c0838112801f032c0708a5b2732066c051400d94b6060c0394007830601ec05b806d00021f4c003800d0b5e011a006c0010fa6003452d818300021f4c0ef80b9021900360c18429014e035c5a28042800f060c03d80b700da00043e981df030e001483d807b016e01b4000818303be1f4c0c380070aee00143ef87ed204223ba003d40f000b00dc2d78a5a8003060c000801903be001c00781490276039c00240078032060c0068007015e02a2006c1a5030e006400b85f9001a03ac08480cf00ba41b4119400d83061f7c0d281870032005c2fc81e3003e03a4011800d0022032c9d5819502360882011c183003203a43e9801f034a078c0788005025200ec07740058306006400240178306007c09f80f1002e1f4c0e08a5b01d603a4085802e802f00c400380a9006a005a00cc009003e078c0c1806b212200645348b43042e167c09f803f233e10cc0a181df00ee199c00d81090f39006600f8183001e052409d919f042e077c00d400183c6060c1f181e9004e00640428141028e052477d800100f203942048023032e00945eb802b006500960d281e30ffa0092015c0cd005500ce0d2807709ba042c04e80b480571f8c0158673005b1afc089402383d2060c03c840901ca003c00a8031042e06242d38427004202cc24e80330ce61f8c09e400187c600640a08efb0292051c0428015004e085c0f481a503c603f40168091004606242d38427007203e400084ad0241000610b81e90072127401987e306da099408981db0002130c391803d05ca284a019c18300ee04bc2c881ad03363b5c6164023842e07a40c18a5b032e0d9c01980bb178e008c24e812f022500ce0c185ff0ffa0354118819b025e1e7c051402d83d206940f1818301161024016819706ce00cc3fe84dd17ae01da019c1e3034a07a40c1808b081200b40cb83670062085c01980bb021604ac24e803f043a2f5c1c1808f06861e7411480d3010e0452016c183038201945a78025893a02ea00cc18303d2009c01881a503c606540c98b430f7a011400c894501161fec094907101c6102404783670246010411640198f7a2d0c10b81e9012204dc213820b0466009424e849f0092018c00b803f022206fc07d80191df60e0c1c380010e46047c07982c1007a000c0ed802d05b636946d08da902b2026a022c1e9006201e407280930816167c0fe813f002d00c602e81dc804f07a40c187ed0fa61f7c37886e90dba014c23384810816009c2bb80e701ee0524001804d22ca00c403480b911dd00c6000819316860284038813505be274a013c0530dba1ba45f287df0fa6009c0098807019200c2013c6f1032e014c24084670fbe1fb40f48183210a065403480ef026601140dd812d01c2484c056802714d9014e37881e900b2014c03340598dba1ba45f287df0fa607a40f1818300fe02f409e8c591852016424e8121168502f6214805d01d101fe3ef87d303d2060c0408231185241c4035813c80cf060c0b380bc805f01fc1098119005e030c2bd8d76803701e406d8187029600cc085849d00ce006c08c82410186266435f80c48297) (q (ReplayFast.packedGroup 1 0x3d402b8687016d000604b806d030602dc03d81df000e000c0008079011601845f780df09b23bec0a240018006002400f81830002085c0ef81a503c6) (ReplayFast.packedGroup 0 0x40f28a330002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35226 : (runProg 6 (evenMask 217) (s35226,get4 s35226 0) p35226).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [12] 0 0 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 51] [12] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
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
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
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
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h24 h62 h64 h76 h80 h88 h103 h124 h126 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4113 u12 12) u62 62) u76 76) u126 126)
  have u81 := (R (R (R (R Z4114 u12 12) u62 62) u76 76) u126 126)
  have u33 := (R (R (R (R Z4115 u12 12) u62 62) u76 76) u126 126)
  have u97 := (R (R (R (R Z4116 u12 12) u62 62) u76 76) u126 126)
  have u39 := (R (R (R (R (R Z5034 u12 12) u62 62) u76 76) u103 103) u126 126)
  have good : Claims4 f s35226 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3232 u64 64),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z908 u17 17),(R (R Z4975 u12 12) u76 76),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R Z1735 u33 33),(R (R Z6356 u24 24) u88 88),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u109 Z2326 109),Z7362,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z166 u12 12),Z3531,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u93 Z1077 93),Z5158,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1860,Z6540,Z1860,Z1860⟩,⟨(R u49 Z2528 49),(R (R Z7680 u24 24) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z328,Z3774,Z328,Z328⟩,⟨Z1351,Z5526,Z1351,Z1351⟩,⟨(R u39 Z2036 39),Z6742,(R u39 Z2036 39),(R u39 Z2036 39)⟩,(R u113 Z2720 113)⟩,⟨⟨(R Z533 u12 12),Z4825,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1483 29),Z6062,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2203,Z7016,Z2203,Z2203⟩,(R u113 Z2928 113)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u128 (R Z3314 u126 126) 128),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z958 u17 17),(R (R Z4998 u12 12) u76 76),(R Z958 u17 17),(R Z958 u17 17)⟩,⟨Z1765,Z6418,Z1765,Z1765⟩,⟨Z2382,(R (R Z7508 u24 24) u88 88),Z2382,Z2382⟩⟩,⟨⟨(R u1 Z195 1),Z3614,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1144 u88 88),Z5252,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z1917 109),Z6580,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2575,Z7742,Z2575,Z2575⟩⟩,⟨⟨Z360,Z3843,Z360,Z360⟩,⟨Z1384,Z5775,Z1384,Z1384⟩,⟨Z2069,(R (R Z6822 u24 24) u88 88),Z2069,Z2069⟩,(R Z2785 u126 126)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4906 u12 12) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1499 93),Z6132,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2231,(R (R Z7108 u24 24) u88 88),Z2231,Z2231⟩,Z3011⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3357,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z988 u81 81),(R (R (R (R Z5019 u12 12) u62 62) u76 76) u126 126),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1822,(R (R Z6457 u24 24) u88 88),Z1822,Z1822⟩,⟨(R u109 Z2424 109),Z7612,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z270,Z3651,Z270,Z270⟩,⟨(R Z1198 u88 88),Z5326,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1957,Z6624,Z1957,Z1957⟩,⟨(R u113 Z2614 113),Z7803,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3883,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1407,Z5956,Z1407,Z1407⟩,⟨(R u109 Z2116 109),Z6858,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2831⟩,⟨⟨Z722,(R (R Z4928 u12 12) u76 76),Z722,Z722⟩,⟨(R u29 Z1555 29),Z6194,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2266 u12 12) u60 60),Z7150,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,Z3038⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3455,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1024,(R (R (R (R Z5049 u12 12) u62 62) u76 76) u126 126),Z1024,Z1024⟩,⟨Z1838,(R (R Z6488 u24 24) u88 88),Z1838,Z1838⟩,⟨(R u49 Z2492 49),(R (R Z7654 u24 24) u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z293,Z3730,Z293,Z293⟩,⟨Z1323,Z5378,Z1323,Z1323⟩,⟨(R u39 Z1983 39),Z6692,(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z2664⟩,⟨⟨Z495,(R (R Z4746 u12 12) u76 76),Z495,Z495⟩,⟨(R u124 Z1443 124),Z6008,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2177,(R (R Z6973 u24 24) u88 88),Z2177,Z2177⟩,Z2867⟩,⟨⟨(R u80 Z811 80),(R (R Z4947 u12 12) u76 76),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u93 Z1595 93),Z6256,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2301 45),Z7268,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u128 (R u124 Z3090 124) 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R u128 Z3242 128),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z923,(R (R Z4980 u12 12) u76 76),Z923,Z923⟩,⟨Z1750,Z6366,Z1750,Z1750⟩,⟨(R u45 Z2331 45),Z7375,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z177,Z3564,Z177,Z177⟩,⟨(R Z1091 u81 81),(R (R Z5188 u62 62) u126 126),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1864,Z6548,Z1864,Z1864⟩,⟨(R u49 Z2532 49),Z7697,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z334,Z3797,Z334,Z334⟩,⟨Z1355,Z5550,Z1355,Z1355⟩,⟨(R u39 Z2040 39),Z6760,(R u39 Z2040 39),(R u39 Z2040 39)⟩,Z2757⟩,⟨⟨Z554,(R (R Z4847 u62 62) u126 126),Z554,Z554⟩,⟨(R u93 Z1487 93),Z6074,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2209,Z7045,Z2209,Z2209⟩,Z2942⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3320,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z967,(R (R Z5003 u12 12) u76 76),Z967,Z967⟩,⟨Z1800,Z6426,Z1800,Z1800⟩,⟨(R u45 Z2386 45),(R (R Z7567 u24 24) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3619,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1148,(R (R Z5283 u62 62) u126 126),Z1148,Z1148⟩,⟨Z1931,Z6596,Z1931,Z1931⟩,⟨(R u49 Z2579 49),Z7770,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z380,Z3850,Z380,Z380⟩,⟨Z1391,Z5798,Z1391,Z1391⟩,⟨Z2075,(R (R Z6826 u24 24) u88 88),Z2075,Z2075⟩,Z2792⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4912 u12 12) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1503 29),Z6142,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2236,(R (R Z7112 u24 24) u88 88),Z2236,Z2236⟩,(R Z3023 u60 60)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3375,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z993,(R (R Z5025 u12 12) u76 76),Z993,Z993⟩,⟨Z1826,(R (R Z6464 u24 24) u88 88),Z1826,Z1826⟩,⟨(R Z2457 u16 16),(R (R Z7636 u24 24) u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z281,Z3680,Z281,Z281⟩,⟨(R u29 Z1255 29),Z5340,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1963,Z6638,Z1963,Z1963⟩,⟨Z2626,Z7818,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4733 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1411,Z5976,Z1411,Z1411⟩,⟨(R Z2133 u97 97),Z6863,(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R Z2837 u103 103)⟩,⟨⟨(R Z746 u16 16),(R (R Z4933 u12 12) u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1566 29),Z6208,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2270,Z7155,Z2270,Z2270⟩,Z3051⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3488,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1031,Z5061,Z1031,Z1031⟩,⟨Z1848,Z6502,Z1848,Z1848⟩,⟨(R u113 Z2507 113),(R (R Z7662 u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z297,Z3737,Z297,Z297⟩,⟨Z1332,(R (R Z5401 u62 62) u126 126),Z1332,Z1332⟩,⟨(R u39 Z1990 39),Z6717,(R u39 Z1990 39),(R u39 Z1990 39)⟩,(R u124 Z2668 124)⟩,⟨⟨Z505,(R (R Z4766 u62 62) u126 126),Z505,Z505⟩,⟨Z1450,Z6024,Z1450,Z1450⟩,⟨Z2182,(R (R Z6978 u24 24) u88 88),Z2182,Z2182⟩,Z2872⟩,⟨⟨(R u80 Z818 80),(R (R Z4954 u12 12) u76 76),(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6264,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2314 109),Z7318,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u128 (R u124 Z3297 124) 128),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z928,(R (R Z4987 u12 12) u76 76),Z928,Z928⟩,⟨Z1755,Z6396,Z1755,Z1755⟩,⟨(R u45 Z2338 45),Z7498,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z186,Z3582,Z186,Z186⟩,⟨Z1127,Z5196,Z1127,Z1127⟩,⟨Z1868,Z6560,Z1868,Z1868⟩,⟨(R u113 Z2552 113),Z7708,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z348 u103 103),Z3813,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1359,(R (R Z5670 u62 62) u126 126),Z1359,Z1359⟩,⟨Z2046,Z6799,Z2046,Z2046⟩,Z2772⟩,⟨⟨Z558,(R (R Z4866 u62 62) u126 126),Z558,Z558⟩,⟨(R u93 Z1491 93),Z6084,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2219,Z7082,Z2219,Z2219⟩,(R u124 Z2976 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3327,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z972,(R (R Z5008 u12 12) u76 76),Z972,Z972⟩,⟨(R (R Z1813 u97 97) u103 103),Z6436,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z7571 u24 24) u88 88),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨Z244,Z3635,Z244,Z244⟩,⟨Z1187,Z5314,Z1187,Z1187⟩,⟨Z1940,Z6606,Z1940,Z1940⟩,⟨(R u49 Z2590 49),Z7776,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u80 Z388 80),Z3857,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1396,(R (R Z5841 u62 62) u126 126),Z1396,Z1396⟩,⟨(R Z2080 u103 103),Z6840,(R Z2080 u103 103),(R Z2080 u103 103)⟩,(R u39 Z2801 39)⟩,⟨⟨(R Z695 u16 16),(R (R Z4920 u12 12) u76 76),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1528 93),Z6172,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2240,Z7120,Z2240,Z2240⟩,(R u124 Z3029 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3395,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1003,(R (R Z5038 u12 12) u76 76),Z1003,Z1003⟩,⟨Z1830,(R (R Z6472 u24 24) u88 88),Z1830,Z1830⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7640 u24 24) u88 88),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z285,Z3691,Z285,Z285⟩,⟨(R u93 Z1292 93),(R (R Z5350 u62 62) u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1968,Z6648,Z1968,Z1968⟩,Z2651⟩,⟨⟨Z465,(R (R Z4737 u12 12) u76 76),Z465,Z465⟩,⟨Z1415,Z5988,Z1415,Z1415⟩,⟨Z2151,Z6884,Z2151,Z2151⟩,Z2841⟩,⟨⟨(R u80 Z756 80),(R (R Z4938 u12 12) u76 76),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1580 93),Z6224,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u124 Z2276 124),(R (R Z7215 u24 24) u88 88),(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R u124 Z3082 124)⟩⟩,⟨⟨⟨Z141,Z3495,Z141,Z141⟩,⟨(R Z1038 u88 88),Z5081,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1852,Z6516,Z1852,Z1852⟩,⟨(R u113 Z2515 113),(R (R Z7667 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z303,Z3758,Z303,Z303⟩,⟨Z1342,Z5414,Z1342,Z1342⟩,⟨(R u39 Z1998 39),Z6724,(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R u124 Z2674 124)⟩,⟨⟨(R Z509 u76 76),Z4784,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R Z1460 u76 76),Z6038,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2186,Z6993,Z2186,Z2186⟩,(R u128 Z2880 128)⟩,⟨⟨(R u80 (R Z825 u76 76) 80),(R (R Z4959 u12 12) u76 76),(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨(R u80 Z1638 80),Z6276,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 Z2318 109),(R (R Z7334 u24 24) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u128 (R u124 Z3307 124) 128),Z35,Z35⟩,⟨(R Z932 u81 81),(R (R Z4992 u12 12) u76 76),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1760 u97 97),Z6410,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u109 Z2360 109),(R (R Z7504 u24 24) u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z191 u76 76),Z3589,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1139,Z5229,Z1139,Z1139⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6572,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2556 113),Z7733,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3829,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1369,Z5754,Z1369,Z1369⟩,⟨Z2050,(R (R Z6818 u24 24) u88 88),Z2050,Z2050⟩,(R Z2781 u126 126)⟩,⟨⟨(R Z562 u76 76),(R (R Z4887 u62 62) u126 126),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1495 93),Z6114,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2224,Z7089,Z2224,Z2224⟩,(R u124 Z2988 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3341,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z983 u81 81),(R (R Z5014 u12 12) u76 76),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1818,(R (R Z6450 u24 24) u88 88),Z1818,Z1818⟩,⟨(R u109 Z2411 109),(R (R Z7576 u24 24) u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z262,Z3642,Z262,Z262⟩,⟨Z1193,Z5320,Z1193,Z1193⟩,⟨Z1951,Z6616,Z1951,Z1951⟩,⟨(R u113 Z2604 113),Z7798,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u80 Z397 80),Z3875,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1403,(R (R Z5907 u24 24) u88 88),Z1403,Z1403⟩,⟨(R u45 Z2084 45),Z6849,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2817⟩,⟨⟨(R u80 Z710 80),(R (R Z4924 u12 12) u76 76),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1534 93),Z6184,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2247,Z7145,Z2247,Z2247⟩,(R u124 Z3033 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3427,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1017,(R (R Z5043 u12 12) u76 76),Z1017,Z1017⟩,⟨Z1834,(R (R Z6480 u24 24) u88 88),Z1834,Z1834⟩,⟨(R u80 Z2479 80),(R (R Z7645 u24 24) u88 88),(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨Z289,Z3719,Z289,Z289⟩,⟨Z1307,(R (R Z5361 u62 62) u126 126),Z1307,Z1307⟩,⟨Z1973,Z6666,Z1973,Z1973⟩,(R u124 Z2659 124)⟩,⟨⟨(R Z481 u12 12),(R (R Z4741 u12 12) u76 76),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R (R Z1438 u12 12) u60 60),Z6000,(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨Z2164,Z6909,Z2164,Z2164⟩,(R Z2861 u64 64)⟩,⟨⟨Z776,(R (R Z4942 u12 12) u76 76),Z776,Z776⟩,⟨(R u93 Z1591 93),Z6244,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2290 u76 76),(R (R Z7235 u24 24) u88 88),(R Z2290 u76 76),(R Z2290 u76 76)⟩,(R u124 Z3086 124)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3503,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1042,Z5108,Z1042,Z1042⟩,⟨Z1856,Z6528,Z1856,Z1856⟩,⟨(R u49 Z2524 49),(R (R Z7673 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u39 Z315 39),Z3763,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1347,Z5436,Z1347,Z1347⟩,⟨(R u39 Z2032 39),Z6734,(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u113 Z2708 113)⟩,⟨⟨Z524,(R (R Z4797 u62 62) u126 126),Z524,Z524⟩,⟨(R u29 Z1473 29),(R (R Z6054 u24 24) u88 88),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2196,Z7009,Z2196,Z2196⟩,(R u49 Z2895 49)⟩,⟨⟨Z883,(R (R Z4965 u12 12) u76 76),Z883,Z883⟩,⟨Z1712,Z6286,Z1712,Z1712⟩,⟨(R u109 Z2322 109),(R (R Z7338 u24 24) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3234 u64 64),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z920,(R (R (R (R Z4977 u12 12) u62 62) u76 76) u126 126),Z920,Z920⟩,⟨(R Z1736 u33 33),Z6360,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u109 Z2328 109),Z7370,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R Z167 u12 12),Z3534,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u93 Z1082 93),(R (R Z5163 u62 62) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1861,Z6542,Z1861,Z1861⟩,⟨(R u49 Z2529 49),(R (R Z7682 u24 24) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z329,Z3793,Z329,Z329⟩,⟨Z1352,Z5531,Z1352,Z1352⟩,⟨(R u39 Z2037 39),Z6746,(R u39 Z2037 39),(R u39 Z2037 39)⟩,Z2731⟩,⟨⟨(R Z536 u12 12),Z4829,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1484 93),Z6066,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2204,Z7017,Z2204,Z2204⟩,(R u113 Z2933 113)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3317,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z959 u17 17),(R (R (R (R Z5000 u12 12) u62 62) u76 76) u126 126),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u39 Z1782 39),Z6420,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u45 Z2383 45),(R (R Z7509 u24 24) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3615,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1145 u88 88),(R (R Z5256 u62 62) u126 126),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R Z1920 u97 97) u103 103),Z6586,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u49 Z2576 49),Z7748,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z366,Z3847,Z366,Z366⟩,⟨Z1385,(R (R Z5777 u62 62) u126 126),Z1385,Z1385⟩,⟨Z2072,(R (R Z6823 u24 24) u88 88),Z2072,Z2072⟩,(R Z2786 u126 126)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4908 u12 12) u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1500,Z6134,Z1500,Z1500⟩,⟨Z2232,(R (R Z7109 u24 24) u88 88),Z2232,Z2232⟩,Z3018⟩⟩,⟨⟨⟨Z87,Z3359,Z87,Z87⟩,⟨Z989,(R (R Z5020 u12 12) u76 76),Z989,Z989⟩,⟨Z1823,(R (R Z6458 u24 24) u88 88),Z1823,Z1823⟩,⟨Z2435,(R (R Z7633 u24 24) u88 88),Z2435,Z2435⟩⟩,⟨⟨Z275,Z3672,Z275,Z275⟩,⟨(R Z1199 u88 88),Z5330,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1960,Z6630,Z1960,Z1960⟩,⟨(R u113 Z2615 113),Z7804,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3884,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1408,Z5960,Z1408,Z1408⟩,⟨(R u109 Z2121 109),Z6859,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z2834 u103 103)⟩,⟨⟨Z724,(R (R Z4930 u12 12) u76 76),Z724,Z724⟩,⟨(R u29 Z1556 29),Z6196,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2267 u12 12) u60 60),Z7152,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,Z3041⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3460,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1025,(R (R (R (R Z5052 u12 12) u62 62) u76 76) u126 126),Z1025,Z1025⟩,⟨Z1845,Z6496,Z1845,Z1845⟩,⟨(R u49 Z2496 49),(R (R Z7658 u24 24) u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z294,Z3732,Z294,Z294⟩,⟨Z1324,(R (R Z5380 u62 62) u126 126),Z1324,Z1324⟩,⟨(R u39 Z1984 39),Z6694,(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u124 Z2665 124)⟩,⟨⟨Z502,(R (R Z4747 u12 12) u76 76),Z502,Z502⟩,⟨Z1444,Z6012,Z1444,Z1444⟩,⟨Z2178,(R (R Z6974 u24 24) u88 88),Z2178,Z2178⟩,(R u128 Z2868 128)⟩,⟨⟨(R u80 Z812 80),(R (R Z4948 u12 12) u76 76),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1606,Z6258,Z1606,Z1606⟩,⟨(R u45 Z2303 45),Z7269,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u128 (R u124 Z3091 124) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3263,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z924,(R (R Z4982 u12 12) u76 76),Z924,Z924⟩,⟨Z1751,Z6374,Z1751,Z1751⟩,⟨(R u45 Z2333 45),(R (R Z7489 u24 24) u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z179,Z3575,Z179,Z179⟩,⟨Z1095,Z5189,Z1095,Z1095⟩,⟨Z1865,Z6552,Z1865,Z1865⟩,⟨(R u113 Z2549 113),Z7705,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z340,Z3799,Z340,Z340⟩,⟨Z1356,Z5555,Z1356,Z1356⟩,⟨Z2041,(R (R Z6767 u24 24) u88 88),Z2041,Z2041⟩,Z2763⟩,⟨⟨Z555,Z4859,Z555,Z555⟩,⟨(R u93 Z1488 93),Z6076,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2210,Z7047,Z2210,Z2210⟩,Z2946⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3324,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z968,(R (R Z5005 u12 12) u76 76),Z968,Z968⟩,⟨Z1801,Z6428,Z1801,Z1801⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z7568 u24 24) u88 88),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3620,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1167,Z5302,Z1167,Z1167⟩,⟨Z1935,Z6602,Z1935,Z1935⟩,⟨(R u49 Z2586 49),Z7771,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u80 Z381 80),Z3854,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1392,(R (R Z5800 u62 62) u126 126),Z1392,Z1392⟩,⟨Z2076,(R (R Z6827 u24 24) u88 88),Z2076,Z2076⟩,(R u39 Z2795 39)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4915 u12 12) u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1506 29),Z6148,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2237,(R (R Z7113 u24 24) u88 88),Z2237,Z2237⟩,(R Z3024 u60 60)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3382,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z997,(R (R (R (R Z5027 u12 12) u62 62) u76 76) u126 126),Z997,Z997⟩,⟨Z1827,(R (R Z6466 u24 24) u88 88),Z1827,Z1827⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7637 u24 24) u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z282,Z3682,Z282,Z282⟩,⟨(R u93 Z1281 93),Z5342,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1964,Z6640,Z1964,Z1964⟩,⟨Z2628,Z7819,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4734 u12 12) u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1412,Z5980,Z1412,Z1412⟩,⟨Z2136,Z6866,Z2136,Z2136⟩,(R Z2838 u103 103)⟩,⟨⟨(R Z747 u16 16),(R (R (R (R Z4935 u12 12) u62 62) u76 76) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1567 29),Z6210,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u124 Z2271 124),Z7168,(R u124 Z2271 124),(R u124 Z2271 124)⟩,(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3489,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1035,(R (R Z5071 u62 62) u126 126),Z1035,Z1035⟩,⟨Z1849,Z6504,Z1849,Z1849⟩,⟨(R u113 Z2508 113),(R (R Z7663 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z298,Z3738,Z298,Z298⟩,⟨Z1335,(R (R Z5410 u62 62) u126 126),Z1335,Z1335⟩,⟨(R u39 Z1993 39),Z6718,(R u39 Z1993 39),(R u39 Z1993 39)⟩,(R u124 Z2669 124)⟩,⟨⟨(R Z506 u76 76),Z4767,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u124 Z1452 124),Z6030,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2183,(R (R Z6979 u24 24) u88 88),Z2183,Z2183⟩,(R u128 Z2874 128)⟩,⟨⟨(R u80 Z819 80),(R (R Z4955 u12 12) u76 76),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z6268,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2315 109),(R (R Z7320 u24 24) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u128 (R u124 Z3095 124) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 Z3298 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z929,(R (R (R (R Z4989 u12 12) u62 62) u76 76) u126 126),Z929,Z929⟩,⟨Z1756,(R (R Z6402 u24 24) u88 88),Z1756,Z1756⟩,⟨(R u109 Z2356 109),(R (R Z7501 u24 24) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z188 u76 76),Z3585,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1128,Z5198,Z1128,Z1128⟩,⟨Z1869,Z6562,Z1869,Z1869⟩,⟨(R u113 Z2553 113),Z7718,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3818,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1360,Z5671,Z1360,Z1360⟩,⟨Z2047,(R (R Z6806 u24 24) u88 88),Z2047,Z2047⟩,Z2773⟩,⟨⟨(R Z559 u76 76),Z4869,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1492 93),Z6088,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2220,(R (R Z7083 u24 24) u88 88),Z2220,Z2220⟩,Z2982⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3328,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z979,(R (R (R (R Z5010 u12 12) u62 62) u76 76) u126 126),Z979,Z979⟩,⟨(R (R Z1814 u97 97) u103 103),Z6440,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z7572 u24 24) u88 88),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨Z247,Z3637,Z247,Z247⟩,⟨Z1190,Z5315,Z1190,Z1190⟩,⟨Z1943,Z6607,Z1943,Z1943⟩,⟨(R u49 Z2591 49),Z7778,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u80 Z390 80),Z3861,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1400,(R (R Z5845 u62 62) u126 126),Z1400,Z1400⟩,⟨(R Z2081 u103 103),Z6841,(R Z2081 u103 103),(R Z2081 u103 103)⟩,Z2802⟩,⟨⟨Z696,(R (R Z4921 u12 12) u76 76),Z696,Z696⟩,⟨(R u93 Z1529 93),Z6178,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2241,Z7129,Z2241,Z2241⟩,(R u124 Z3030 124)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3399,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1004,(R (R (R (R Z5040 u12 12) u62 62) u76 76) u126 126),Z1004,Z1004⟩,⟨Z1831,(R (R Z6474 u24 24) u88 88),Z1831,Z1831⟩,⟨(R u128 Z2469 128),(R (R Z7641 u24 24) u88 88),(R u128 Z2469 128),(R u128 Z2469 128)⟩⟩,⟨⟨Z286,Z3706,Z286,Z286⟩,⟨(R u93 Z1293 93),Z5353,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1969,Z6656,Z1969,Z1969⟩,(R Z2652 u60 60)⟩,⟨⟨Z469,(R (R Z4738 u12 12) u76 76),Z469,Z469⟩,⟨Z1418,Z5992,Z1418,Z1418⟩,⟨Z2152,(R (R Z6889 u24 24) u88 88),Z2152,Z2152⟩,Z2843⟩,⟨⟨(R u80 Z757 80),(R (R Z4939 u12 12) u76 76),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1581 93),Z6228,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2279,(R (R Z7227 u24 24) u88 88),Z2279,Z2279⟩,(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨⟨Z147,Z3496,Z147,Z147⟩,⟨Z1039,(R (R Z5086 u62 62) u126 126),Z1039,Z1039⟩,⟨Z1853,Z6518,Z1853,Z1853⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z7669 u24 24) u88 88),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z308,Z3759,Z308,Z308⟩,⟨Z1343,(R (R Z5417 u62 62) u126 126),Z1343,Z1343⟩,⟨(R u39 Z1999 39),Z6725,(R u39 Z1999 39),(R u39 Z1999 39)⟩,Z2677⟩,⟨⟨Z510,Z4787,Z510,Z510⟩,⟨(R u29 Z1468 29),Z6046,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2187,Z6994,Z2187,Z2187⟩,(R u128 Z2883 128)⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4960 u12 12) u76 76),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z6278,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u109 Z2319 109),(R (R Z7335 u24 24) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u128 (R u124 Z3308 124) 128),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z933 u81 81),(R (R Z4993 u12 12) u76 76),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R Z1761 u97 97),Z6412,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u109 Z2362 109),(R (R Z7505 u24 24) u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R Z192 u76 76),Z3591,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1140,Z5231,Z1140,Z1140⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6574,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2557 113),Z7734,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z353,Z3830,Z353,Z353⟩,⟨Z1370,Z5757,Z1370,Z1370⟩,⟨Z2056,(R (R Z6819 u24 24) u88 88),Z2056,Z2056⟩,(R Z2782 u126 126)⟩,⟨⟨(R Z563 u76 76),(R (R Z4903 u62 62) u126 126),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1496 93),Z6118,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2225,(R (R Z7095 u24 24) u88 88),Z2225,Z2225⟩,Z2992⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3351,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z984 u81 81),(R (R Z5015 u12 12) u76 76),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1819,(R (R Z6452 u24 24) u88 88),Z1819,Z1819⟩,⟨(R u109 Z2412 109),Z7589,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z263,Z3644,Z263,Z263⟩,⟨(R Z1195 u88 88),Z5321,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1953,Z6618,Z1953,Z1953⟩,⟨(R u113 Z2605 113),Z7799,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z402 u88 88),Z3880,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1404,Z5910,Z1404,Z1404⟩,⟨(R Z2107 u33 33),Z6850,(R Z2107 u33 33),(R Z2107 u33 33)⟩,Z2820⟩,⟨⟨(R u80 Z711 80),(R (R Z4925 u12 12) u76 76),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R Z1552 u126 126),(R (R Z6186 u24 24) u88 88),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨Z2253,Z7146,Z2253,Z2253⟩,(R u124 Z3034 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3430,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1018,(R (R (R (R Z5045 u12 12) u62 62) u76 76) u126 126),Z1018,Z1018⟩,⟨Z1835,(R (R Z6482 u24 24) u88 88),Z1835,Z1835⟩,⟨(R u128 (R u80 Z2480 80) 128),(R (R Z7646 u24 24) u88 88),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨Z290,Z3725,Z290,Z290⟩,⟨Z1315,Z5373,Z1315,Z1315⟩,⟨Z1974,Z6668,Z1974,Z1974⟩,Z2661⟩,⟨⟨(R Z483 u12 12),(R (R Z4742 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R (R Z1439 u12 12) u60 60),Z6002,(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨Z2170,(R (R Z6920 u24 24) u88 88),Z2170,Z2170⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨(R u80 Z805 80),(R (R Z4943 u12 12) u76 76),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u93 Z1592 93),(R (R Z6246 u24 24) u88 88),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2297 45),(R (R Z7236 u24 24) u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u124 Z3087 124)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3505,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u29 Z1044 29),Z5120,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1857,Z6534,Z1857,Z1857⟩,⟨(R u49 Z2525 49),(R (R Z7674 u24 24) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u39 Z318 39),Z3764,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1348,(R (R Z5441 u62 62) u126 126),Z1348,Z1348⟩,⟨(R u39 Z2033 39),Z6735,(R u39 Z2033 39),(R u39 Z2033 39)⟩,(R u113 Z2713 113)⟩,⟨⟨Z525,(R (R Z4811 u62 62) u126 126),Z525,Z525⟩,⟨(R u29 Z1474 29),(R (R Z6056 u24 24) u88 88),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2197,Z7010,Z2197,Z2197⟩,(R u49 Z2907 49)⟩,⟨⟨Z894,(R (R Z4968 u12 12) u76 76),Z894,Z894⟩,⟨Z1723,Z6288,Z1723,Z1723⟩,⟨(R u109 Z2323 109),(R (R Z7339 u24 24) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3235 u64 64),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z921,(R (R Z4978 u12 12) u76 76),Z921,Z921⟩,⟨(R Z1737 u33 33),Z6362,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨Z2329,Z7371,Z2329,Z2329⟩⟩,⟨⟨Z173,Z3536,Z173,Z173⟩,⟨(R u93 Z1083 93),(R (R Z5176 u62 62) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1862,Z6544,Z1862,Z1862⟩,⟨(R u49 Z2530 49),(R (R Z7685 u24 24) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z331,Z3794,Z331,Z331⟩,⟨Z1353,(R (R Z5540 u62 62) u126 126),Z1353,Z1353⟩,⟨(R u39 Z2038 39),(R (R Z6752 u24 24) u88 88),(R u39 Z2038 39),(R u39 Z2038 39)⟩,Z2734⟩,⟨⟨Z550,Z4831,Z550,Z550⟩,⟨(R u93 Z1485 93),Z6070,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2205,Z7039,Z2205,Z2205⟩,(R u113 Z2934 113)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3318,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z960 u17 17),(R (R Z5001 u12 12) u76 76),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R Z1789 u33 33),Z6422,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z7510 u24 24) u88 88),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3616,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1146,Z5257,Z1146,Z1146⟩,⟨Z1924,Z6592,Z1924,Z1924⟩,⟨(R u49 Z2577 49),Z7749,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3848,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1386,(R (R Z5784 u62 62) u126 126),Z1386,Z1386⟩,⟨Z2073,(R (R Z6824 u24 24) u88 88),Z2073,Z2073⟩,Z2787⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4910 u12 12) u76 76),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1501 29),Z6136,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2233,(R (R Z7110 u24 24) u88 88),Z2233,Z2233⟩,(R Z3020 u60 60)⟩⟩,⟨⟨⟨Z88,Z3372,Z88,Z88⟩,⟨Z991,(R (R Z5022 u12 12) u76 76),Z991,Z991⟩,⟨Z1824,(R (R Z6460 u24 24) u88 88),Z1824,Z1824⟩,⟨Z2446,(R (R Z7634 u24 24) u88 88),Z2446,Z2446⟩⟩,⟨⟨Z276,Z3675,Z276,Z276⟩,⟨Z1200,Z5333,Z1200,Z1200⟩,⟨Z1961,Z6632,Z1961,Z1961⟩,⟨(R u113 Z2616 113),Z7805,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3885,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1409,Z5964,Z1409,Z1409⟩,⟨(R u109 Z2122 109),Z6860,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2835⟩,⟨⟨Z741,(R (R Z4931 u12 12) u76 76),Z741,Z741⟩,⟨(R u29 Z1557 29),Z6200,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2268 u12 12) u60 60),Z7153,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,Z3042⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3464,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1029,(R (R Z5053 u12 12) u76 76),Z1029,Z1029⟩,⟨Z1846,Z6498,Z1846,Z1846⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z7660 u24 24) u88 88),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z295,Z3733,Z295,Z295⟩,⟨Z1327,Z5381,Z1327,Z1327⟩,⟨(R u39 Z1987 39),Z6696,(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z2666⟩,⟨⟨Z503,(R (R (R (R Z4749 u12 12) u62 62) u76 76) u126 126),Z503,Z503⟩,⟨(R u124 Z1446 124),Z6016,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2179,(R (R Z6975 u24 24) u88 88),Z2179,Z2179⟩,Z2869⟩,⟨⟨(R u80 Z813 80),(R (R (R (R Z4950 u12 12) u62 62) u76 76) u126 126),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R (R Z1627 u16 16) u24 24),Z6260,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 Z2312 45),Z7279,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u128 (R u124 Z3295 124) 128),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z926,(R (R Z4984 u12 12) u76 76),Z926,Z926⟩,⟨Z1752,Z6376,Z1752,Z1752⟩,⟨(R u45 Z2334 45),Z7491,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z180,Z3578,Z180,Z180⟩,⟨Z1114,Z5193,Z1114,Z1114⟩,⟨Z1866,Z6554,Z1866,Z1866⟩,⟨(R u113 Z2550 113),Z7706,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z343,Z3800,Z343,Z343⟩,⟨Z1357,Z5592,Z1357,Z1357⟩,⟨Z2044,Z6771,Z2044,Z2044⟩,Z2764⟩,⟨⟨Z556,Z4862,Z556,Z556⟩,⟨(R u93 Z1489 93),Z6078,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2212,Z7054,Z2212,Z2212⟩,(R Z2970 u60 60)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3325,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z969,(R (R Z5006 u12 12) u76 76),Z969,Z969⟩,⟨Z1811,Z6432,Z1811,Z1811⟩,⟨(R u45 Z2394 45),(R (R Z7569 u24 24) u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3632,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1172 u24 24),Z5309,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1936,Z6604,Z1936,Z1936⟩,⟨(R u49 Z2588 49),Z7772,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u80 Z384 80),Z3855,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1394,(R (R Z5812 u62 62) u126 126),Z1394,Z1394⟩,⟨(R Z2077 u103 103),Z6831,(R Z2077 u103 103),(R Z2077 u103 103)⟩,Z2796⟩,⟨⟨Z671,(R (R Z4917 u12 12) u76 76),Z671,Z671⟩,⟨(R u29 Z1508 29),Z6152,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2238,(R (R Z7115 u24 24) u88 88),Z2238,Z2238⟩,(R u124 Z3026 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3388,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z998,(R (R Z5028 u12 12) u76 76),Z998,Z998⟩,⟨Z1828,(R (R Z6468 u24 24) u88 88),Z1828,Z1828⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7638 u24 24) u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z283,Z3684,Z283,Z283⟩,⟨(R u93 Z1286 93),Z5345,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1966,Z6644,Z1966,Z1966⟩,(R Z2649 u60 60)⟩,⟨⟨Z455,(R (R Z4735 u12 12) u76 76),Z455,Z455⟩,⟨Z1413,(R (R Z5982 u24 24) u88 88),Z1413,Z1413⟩,⟨Z2145,Z6871,Z2145,Z2145⟩,(R Z2839 u103 103)⟩,⟨⟨(R Z748 u16 16),(R (R Z4936 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1568 29),Z6212,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2273,(R (R Z7176 u24 24) u88 88),Z2273,Z2273⟩,(R u124 Z3080 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3491,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1036 u88 88),Z5072,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1850,Z6508,Z1850,Z1850⟩,⟨(R u113 Z2511 113),(R (R Z7664 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z299,Z3739,Z299,Z299⟩,⟨Z1336,Z5411,Z1336,Z1336⟩,⟨(R u39 Z1995 39),(R (R Z6719 u24 24) u88 88),(R u39 Z1995 39),(R u39 Z1995 39)⟩,(R u124 Z2671 124)⟩,⟨⟨(R Z507 u76 76),Z4775,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u124 Z1454 124),Z6034,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨Z2184,(R (R Z6980 u24 24) u88 88),Z2184,Z2184⟩,(R u128 Z2877 128)⟩,⟨⟨(R u80 Z823 80),(R (R Z4956 u12 12) u76 76),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6270,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2316 109),(R (R Z7332 u24 24) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u128 (R u124 Z3096 124) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u128 Z3299 128),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z930 u81 81),(R (R Z4990 u12 12) u76 76),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1757,(R (R Z6404 u24 24) u88 88),Z1757,Z1757⟩,⟨(R u109 Z2357 109),(R (R Z7502 u24 24) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z189 u76 76),Z3586,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1131,Z5202,Z1131,Z1131⟩,⟨Z1870,Z6564,Z1870,Z1870⟩,⟨(R u113 Z2554 113),Z7719,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z350 u103 103),Z3823,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1364,(R (R Z5696 u62 62) u126 126),Z1364,Z1364⟩,⟨Z2048,Z6810,Z2048,Z2048⟩,Z2776⟩,⟨⟨(R Z560 u76 76),Z4872,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1493 93),Z6094,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2222,Z7085,Z2222,Z2222⟩,(R u124 Z2986 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3335,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z980,(R (R Z5011 u12 12) u76 76),Z980,Z980⟩,⟨(R Z1815 u97 97),Z6442,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u45 Z2398 45),(R (R Z7574 u24 24) u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z251,Z3639,Z251,Z251⟩,⟨Z1191,Z5317,Z1191,Z1191⟩,⟨Z1945,Z6608,Z1945,Z1945⟩,⟨(R u113 Z2602 113),Z7783,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z392,Z3866,Z392,Z392⟩,⟨Z1401,(R (R Z5871 u62 62) u126 126),Z1401,Z1401⟩,⟨Z2082,Z6842,Z2082,Z2082⟩,(R u39 Z2807 39)⟩,⟨⟨(R u80 Z708 80),(R (R Z4922 u12 12) u76 76),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1531 93),Z6180,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2242,Z7137,Z2242,Z2242⟩,(R u124 Z3031 124)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3413,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1005,(R (R Z5041 u12 12) u76 76),Z1005,Z1005⟩,⟨Z1832,(R (R Z6476 u24 24) u88 88),Z1832,Z1832⟩,⟨(R u128 (R u80 Z2471 80) 128),(R (R Z7643 u24 24) u88 88),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩⟩,⟨⟨Z287,Z3708,Z287,Z287⟩,⟨(R u93 Z1299 93),Z5357,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1971,Z6660,Z1971,Z1971⟩,(R Z2653 u60 60)⟩,⟨⟨Z476,(R (R Z4739 u12 12) u76 76),Z476,Z476⟩,⟨Z1424,Z5996,Z1424,Z1424⟩,⟨Z2156,Z6899,Z2156,Z2156⟩,Z2846⟩,⟨⟨(R u80 Z758 80),(R (R Z4940 u12 12) u76 76),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1582 93),Z6240,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u124 Z2282 124),(R (R Z7230 u24 24) u88 88),(R u124 Z2282 124),(R u124 Z2282 124)⟩,(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨⟨Z148,Z3498,Z148,Z148⟩,⟨(R Z1040 u88 88),Z5087,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1854,Z6520,Z1854,Z1854⟩,⟨Z2522,(R (R Z7670 u24 24) u88 88),Z2522,Z2522⟩⟩,⟨⟨(R u39 Z309 39),Z3761,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1344,Z5418,Z1344,Z1344⟩,⟨(R u39 Z2001 39),Z6729,(R u39 Z2001 39),(R u39 Z2001 39)⟩,Z2681⟩,⟨⟨(R Z511 u76 76),Z4792,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1470 29),Z6050,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2188,Z6995,Z2188,Z2188⟩,(R Z2889 u88 88)⟩,⟨⟨(R u80 (R Z828 u76 76) 80),(R (R Z4962 u12 12) u76 76),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u80 Z1644 80),Z6280,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u109 Z2320 109),(R (R Z7336 u24 24) u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u128 (R u124 Z3309 124) 128),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z934 u81 81),(R (R Z4996 u12 12) u76 76),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1762 u97 97),Z6414,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u109 Z2364 109),(R (R Z7506 u24 24) u88 88),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R Z193 u76 76),Z3595,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R Z1142 u88 88),(R (R Z5245 u62 62) u126 126),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z1905 109),Z6576,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2558 113),Z7735,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z354,Z3832,Z354,Z354⟩,⟨Z1380,Z5768,Z1380,Z1380⟩,⟨Z2067,(R (R Z6820 u24 24) u88 88),Z2067,Z2067⟩,Z2783⟩,⟨⟨Z564,(R (R Z4904 u12 12) u76 76),Z564,Z564⟩,⟨(R u93 Z1497 93),(R (R Z6122 u24 24) u88 88),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2229,Z7101,Z2229,Z2229⟩,(R Z2997 u126 126)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3352,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z985 u81 81),(R (R Z5016 u12 12) u76 76),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1820,(R (R Z6454 u24 24) u88 88),Z1820,Z1820⟩,⟨(R u109 Z2420 109),Z7605,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z267,Z3647,Z267,Z267⟩,⟨(R Z1196 u88 88),Z5323,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1954,Z6620,Z1954,Z1954⟩,⟨(R u113 Z2612 113),Z7800,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z406,Z3881,Z406,Z406⟩,⟨Z1405,Z5946,Z1405,Z1405⟩,⟨(R u109 Z2110 109),Z6856,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2822⟩,⟨⟨(R u80 Z712 80),(R (R Z4926 u12 12) u76 76),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1553,(R (R Z6188 u24 24) u88 88),Z1553,Z1553⟩,⟨(R Z2263 u60 60),Z7148,(R Z2263 u60 60),(R Z2263 u60 60)⟩,(R u124 Z3035 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3451,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1019,(R (R Z5046 u12 12) u76 76),Z1019,Z1019⟩,⟨Z1836,(R (R Z6484 u24 24) u88 88),Z1836,Z1836⟩,⟨(R u128 (R u80 Z2481 80) 128),(R (R Z7652 u24 24) u88 88),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨Z291,Z3726,Z291,Z291⟩,⟨Z1321,Z5375,Z1321,Z1321⟩,⟨Z1975,Z6676,Z1975,Z1975⟩,(R u124 Z2662 124)⟩,⟨⟨Z491,(R (R Z4744 u12 12) u76 76),Z491,Z491⟩,⟨Z1440,Z6004,Z1440,Z1440⟩,⟨Z2171,(R (R Z6947 u24 24) u88 88),Z2171,Z2171⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨(R u80 Z806 80),(R (R Z4945 u12 12) u76 76),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1593 93),(R (R Z6248 u24 24) u88 88),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2299 45),Z7265,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u124 Z3088 124)⟩⟩,⟨⟨⟨Z164,Z3506,Z164,Z164⟩,⟨(R u93 Z1070 93),Z5134,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1858,Z6536,Z1858,Z1858⟩,⟨(R u49 Z2526 49),(R (R Z7675 u24 24) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u39 Z320 39),Z3765,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1349,(R (R Z5452 u62 62) u126 126),Z1349,Z1349⟩,⟨(R u39 Z2034 39),(R (R Z6736 u24 24) u88 88),(R u39 Z2034 39),(R u39 Z2034 39)⟩,(R u113 Z2714 113)⟩,⟨⟨Z528,Z4819,Z528,Z528⟩,⟨(R u29 Z1475 29),Z6058,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2198,Z7013,Z2198,Z2198⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z906 u17 17),(R (R Z4970 u12 12) u76 76),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R Z1733 u33 33),Z6352,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u109 Z2324 109),(R (R Z7340 u24 24) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3237,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z922,(R (R Z4979 u12 12) u76 76),Z922,Z922⟩,⟨Z1749,Z6364,Z1749,Z1749⟩,⟨(R u45 Z2330 45),Z7373,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z174,Z3543,Z174,Z174⟩,⟨(R u93 Z1088 93),Z5182,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1863,Z6546,Z1863,Z1863⟩,⟨(R u49 Z2531 49),Z7689,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z332,Z3795,Z332,Z332⟩,⟨Z1354,Z5547,Z1354,Z1354⟩,⟨(R u39 Z2039 39),Z6756,(R u39 Z2039 39),(R u39 Z2039 39)⟩,Z2750⟩,⟨⟨Z551,Z4843,Z551,Z551⟩,⟨(R u93 Z1486 93),Z6072,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2206,(R (R Z7041 u24 24) u88 88),Z2206,Z2206⟩,(R u113 Z2939 113)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3319,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z962 u17 17),(R (R Z5002 u12 12) u76 76),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1799,Z6424,Z1799,Z1799⟩,⟨(R u45 Z2385 45),Z7546,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3618,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1147 u88 88),Z5281,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1925,Z6594,Z1925,Z1925⟩,⟨(R u49 Z2578 49),Z7769,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3849,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1388,Z5785,Z1388,Z1388⟩,⟨Z2074,(R (R Z6825 u24 24) u88 88),Z2074,Z2074⟩,Z2789⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4911 u12 12) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1502 29),Z6140,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2235,(R (R Z7111 u24 24) u88 88),Z2235,Z2235⟩,(R Z3022 u60 60)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3373,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z992,(R (R Z5023 u12 12) u76 76),Z992,Z992⟩,⟨Z1825,(R (R Z6462 u24 24) u88 88),Z1825,Z1825⟩,⟨(R Z2456 u64 64),(R (R Z7635 u24 24) u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z277,Z3679,Z277,Z277⟩,⟨Z1254,Z5336,Z1254,Z1254⟩,⟨Z1962,Z6636,Z1962,Z1962⟩,⟨(R u113 Z2617 113),Z7806,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3886,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1410,Z5968,Z1410,Z1410⟩,⟨(R u109 Z2128 109),Z6861,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R Z2836 u103 103)⟩,⟨⟨Z742,(R (R Z4932 u12 12) u76 76),Z742,Z742⟩,⟨(R u29 Z1565 29),Z6204,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2269,Z7154,Z2269,Z2269⟩,Z3044⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3465,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1030,(R (R (R (R Z5056 u12 12) u62 62) u76 76) u126 126),Z1030,Z1030⟩,⟨Z1847,Z6500,Z1847,Z1847⟩,⟨(R u113 Z2506 113),(R (R Z7661 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z296,Z3735,Z296,Z296⟩,⟨Z1329,Z5383,Z1329,Z1329⟩,⟨(R u39 Z1989 39),Z6704,(R u39 Z1989 39),(R u39 Z1989 39)⟩,Z2667⟩,⟨⟨Z504,(R (R Z4750 u12 12) u76 76),Z504,Z504⟩,⟨(R u124 Z1448 124),Z6020,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2180,(R (R Z6976 u24 24) u88 88),Z2180,Z2180⟩,(R u128 Z2871 128)⟩,⟨⟨(R u80 Z817 80),(R (R Z4951 u12 12) u76 76),(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R (R Z1628 u24 24) u64 64),Z6262,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2313 109),(R (R Z7308 u24 24) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 (R u124 Z3296 124) 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z927,(R (R Z4985 u12 12) u76 76),Z927,Z927⟩,⟨Z1754,Z6392,Z1754,Z1754⟩,⟨(R u45 Z2336 45),Z7494,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z183,Z3581,Z183,Z183⟩,⟨(R Z1119 u24 24),Z5194,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1867,Z6556,Z1867,Z1867⟩,⟨(R u113 Z2551 113),Z7707,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z347,Z3811,Z347,Z347⟩,⟨Z1358,Z5610,Z1358,Z1358⟩,⟨Z2045,(R (R Z6794 u24 24) u88 88),Z2045,Z2045⟩,Z2770⟩,⟨⟨Z557,Z4864,Z557,Z557⟩,⟨(R u93 Z1490 93),Z6080,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2217,(R (R Z7056 u24 24) u88 88),Z2217,Z2217⟩,(R u124 Z2975 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3326,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z971,(R (R Z5007 u12 12) u76 76),Z971,Z971⟩,⟨(R (R Z1812 u97 97) u103 103),Z6434,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u45 Z2395 45),(R (R Z7570 u24 24) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3633,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1186,(R (R Z5312 u62 62) u126 126),Z1186,Z1186⟩,⟨Z1937,Z6605,Z1937,Z1937⟩,⟨(R u49 Z2589 49),Z7774,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z386,Z3856,Z386,Z386⟩,⟨Z1395,Z5813,Z1395,Z1395⟩,⟨(R Z2078 u103 103),Z6839,(R Z2078 u103 103),(R Z2078 u103 103)⟩,(R u39 Z2797 39)⟩,⟨⟨(R Z694 u16 16),(R (R (R (R Z4919 u12 12) u62 62) u76 76) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1527 93),Z6160,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2239,(R (R Z7116 u24 24) u88 88),Z2239,Z2239⟩,(R u124 Z3028 124)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3393,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z999,(R (R Z5036 u12 12) u76 76),Z999,Z999⟩,⟨Z1829,(R (R Z6470 u24 24) u88 88),Z1829,Z1829⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7639 u24 24) u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z284,Z3688,Z284,Z284⟩,⟨(R u93 Z1287 93),Z5346,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1967,Z6646,Z1967,Z1967⟩,(R Z2650 u60 60)⟩,⟨⟨Z459,(R (R Z4736 u12 12) u76 76),Z459,Z459⟩,⟨Z1414,(R (R Z5984 u24 24) u88 88),Z1414,Z1414⟩,⟨Z2150,Z6872,Z2150,Z2150⟩,Z2840⟩,⟨⟨(R u80 Z755 80),(R (R Z4937 u12 12) u76 76),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1569 29),Z6216,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u124 Z2274 124),(R (R Z7203 u24 24) u88 88),(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u124 Z3081 124)⟩⟩,⟨⟨⟨Z139,Z3493,Z139,Z139⟩,⟨(R Z1037 u88 88),Z5073,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1851,Z6512,Z1851,Z1851⟩,⟨(R u113 Z2512 113),(R (R Z7665 u24 24) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z300,Z3756,Z300,Z300⟩,⟨Z1341,(R (R Z5413 u62 62) u126 126),Z1341,Z1341⟩,⟨(R u39 Z1996 39),Z6723,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u124 Z2672 124)⟩,⟨⟨(R Z508 u76 76),Z4783,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u124 Z1457 124),Z6036,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2185,Z6984,Z2185,Z2185⟩,Z2878⟩,⟨⟨(R u80 (R Z824 u76 76) 80),(R (R Z4957 u12 12) u76 76),(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z6272,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2317 109),(R (R Z7333 u24 24) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u128 (R u124 Z3097 124) 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R u128 Z3300 128),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z931 u81 81),(R (R Z4991 u12 12) u76 76),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R Z1759 u97 97),Z6408,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u109 Z2359 109),(R (R Z7503 u24 24) u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z190,Z3587,Z190,Z190⟩,⟨Z1138,Z5209,Z1138,Z1138⟩,⟨Z1871,Z6570,Z1871,Z1871⟩,⟨(R u113 Z2555 113),Z7723,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z351 u103 103),Z3826,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1368,(R (R Z5707 u62 62) u126 126),Z1368,Z1368⟩,⟨Z2049,Z6811,Z2049,Z2049⟩,Z2779⟩,⟨⟨(R Z561 u76 76),(R (R Z4874 u62 62) u126 126),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1494 93),Z6096,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2223,Z7088,Z2223,Z2223⟩,(R u124 Z2987 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3339,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z981,(R (R Z5012 u12 12) u76 76),Z981,Z981⟩,⟨(R (R Z1817 u97 97) u103 103),Z6444,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u109 Z2409 109),(R (R Z7575 u24 24) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z261,Z3641,Z261,Z261⟩,⟨Z1192,Z5318,Z1192,Z1192⟩,⟨Z1948,Z6614,Z1948,Z1948⟩,⟨(R u113 Z2603 113),Z7797,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u80 Z394 80),Z3868,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1402,Z5879,Z1402,Z1402⟩,⟨Z2083,Z6848,Z2083,Z2083⟩,Z2809⟩,⟨⟨(R u80 Z709 80),(R (R Z4923 u12 12) u76 76),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1532 93),Z6182,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2243,Z7138,Z2243,Z2243⟩,(R u124 Z3032 124)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3422,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1009,(R (R Z5042 u12 12) u76 76),Z1009,Z1009⟩,⟨Z1833,(R (R Z6478 u24 24) u88 88),Z1833,Z1833⟩,⟨(R u80 Z2476 80),(R (R Z7644 u24 24) u88 88),(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨Z288,Z3716,Z288,Z288⟩,⟨(R Z1304 u81 81),Z5358,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z1972,Z6664,Z1972,Z1972⟩,(R Z2654 u60 60)⟩,⟨⟨Z478,(R (R Z4740 u12 12) u76 76),Z478,Z478⟩,⟨(R (R Z1437 u12 12) u60 60),Z5998,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨Z2162,Z6907,Z2162,Z2162⟩,Z2852⟩,⟨⟨(R u80 Z759 80),(R (R Z4941 u12 12) u76 76),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1590 93),Z6242,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u124 Z2285 124),(R (R Z7231 u24 24) u88 88),(R u124 Z2285 124),(R u124 Z2285 124)⟩,(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨⟨Z160,Z3500,Z160,Z160⟩,⟨(R Z1041 u88 88),(R (R Z5100 u62 62) u126 126),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1855,Z6524,Z1855,Z1855⟩,⟨(R u49 Z2523 49),(R (R Z7671 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u39 Z310 39),Z3762,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1345,Z5424,Z1345,Z1345⟩,⟨Z2030,Z6731,Z2030,Z2030⟩,(R u49 Z2682 49)⟩,⟨⟨Z512,Z4793,Z512,Z512⟩,⟨(R u29 Z1471 29),Z6052,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2189,Z7001,Z2189,Z2189⟩,Z2893⟩,⟨⟨(R u80 (R Z829 u76 76) 80),(R (R (R (R Z4964 u12 12) u62 62) u76 76) u126 126),(R u80 (R Z829 u76 76) 80),(R u80 (R Z829 u76 76) 80)⟩,⟨(R u128 (R u80 Z1651 80) 128),Z6284,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u109 Z2321 109),(R (R Z7337 u24 24) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u128 Z3310 128),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z936,(R (R Z4997 u12 12) u76 76),Z936,Z936⟩,⟨(R Z1763 u97 97),Z6416,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R Z2381 u126 126),(R (R Z7507 u24 24) u88 88),(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨Z194,Z3613,Z194,Z194⟩,⟨(R Z1143 u88 88),Z5248,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z1906 109),Z6578,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2574,Z7741,Z2574,Z2574⟩⟩,⟨⟨Z357,Z3842,Z357,Z357⟩,⟨Z1381,(R (R Z5772 u62 62) u126 126),Z1381,Z1381⟩,⟨Z2068,(R (R Z6821 u24 24) u88 88),Z2068,Z2068⟩,(R Z2784 u126 126)⟩,⟨⟨Z618,(R (R Z4905 u12 12) u76 76),Z618,Z618⟩,⟨(R u93 Z1498 93),(R (R Z6124 u24 24) u88 88),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2230,(R (R Z7107 u24 24) u88 88),Z2230,Z2230⟩,Z2999⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3355,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z986 u81 81),(R (R Z5017 u12 12) u76 76),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1821,(R (R Z6456 u24 24) u88 88),Z1821,Z1821⟩,⟨(R u109 Z2421 109),Z7606,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z268,Z3649,Z268,Z268⟩,⟨(R Z1197 u88 88),(R (R Z5325 u62 62) u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1956,Z6622,Z1956,Z1956⟩,⟨(R u113 Z2613 113),Z7801,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3882,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1406,Z5947,Z1406,Z1406⟩,⟨(R u109 Z2115 109),Z6857,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2828⟩,⟨⟨(R u80 Z713 80),(R (R Z4927 u12 12) u76 76),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u29 Z1554 29),Z6192,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2265 u12 12) u60 60),Z7149,(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,Z3037⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3452,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1023,(R (R Z5047 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1837,(R (R Z6486 u24 24) u88 88),Z1837,Z1837⟩,⟨(R u49 Z2490 49),(R (R Z7653 u24 24) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z292,Z3729,Z292,Z292⟩,⟨Z1322,Z5376,Z1322,Z1322⟩,⟨Z1976,Z6680,Z1976,Z1976⟩,(R u124 Z2663 124)⟩,⟨⟨Z492,(R (R Z4745 u12 12) u76 76),Z492,Z492⟩,⟨Z1441,Z6006,Z1441,Z1441⟩,⟨Z2176,(R (R Z6971 u24 24) u88 88),Z2176,Z2176⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨(R u80 Z807 80),(R (R Z4946 u12 12) u76 76),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1594 93),Z6252,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2300 45),Z7266,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3528,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u93 Z1076 93),Z5137,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1859,Z6538,Z1859,Z1859⟩,⟨(R u49 Z2527 49),(R (R Z7678 u24 24) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z321,Z3767,Z321,Z321⟩,⟨Z1350,(R (R Z5508 u62 62) u126 126),Z1350,Z1350⟩,⟨(R u39 Z2035 39),Z6740,(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R u113 Z2719 113)⟩,⟨⟨Z531,Z4822,Z531,Z531⟩,⟨(R u29 Z1476 29),Z6060,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2199,Z7014,Z2199,Z2199⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z907 u17 17),(R (R Z4973 u12 12) u76 76),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R Z1734 u33 33),(R (R Z6354 u24 24) u88 88),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u109 Z2325 109),(R (R Z7341 u24 24) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3211⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35226 ok35226)
