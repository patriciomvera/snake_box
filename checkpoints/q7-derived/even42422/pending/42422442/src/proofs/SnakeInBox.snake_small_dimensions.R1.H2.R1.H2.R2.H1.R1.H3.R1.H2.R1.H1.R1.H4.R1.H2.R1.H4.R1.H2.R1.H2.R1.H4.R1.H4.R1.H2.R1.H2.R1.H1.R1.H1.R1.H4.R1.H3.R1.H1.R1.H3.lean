import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s33812 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 57349) (lf 57349)) (node (lf 10625612834976808796184) (lf 98966515908636) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12953559197) (lf 138551887888456) (lf 12953559197) (lf 12953559197)) (node (lf 15101304989) (lf 828752495148040224) (lf 15101304989) (lf 15101304989))) (node (node (lf 7453250302387237781643) (lf 3506491) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15771984011) (lf 9298113863140357341214) (lf 15771984011) (lf 15771984011)) (node (lf 5839069255) (lf 1130504671472320532) (lf 5839069255) (lf 5839069255)) (node (lf 15638241477) (lf 8781478931584518651940) (lf 15638241477) (lf 15638241477))) (node (node (lf 29139004465157) (lf 3252619) (lf 29139004465157) (lf 29139004465157)) (node (lf 31339638579237) (lf 109962706092076) (lf 31339638579237) (lf 31339638579237)) (node (lf 114912724033677) (lf 1130534360702631992) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127590573) (lf 8781713156148537688168) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3825410071) (lf 98966247473176) (lf 3825410071) (lf 3825410071)) (node (lf 9076626847213796245654) (lf 112162266251316) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5839151175) (lf 1044912086343483404) (lf 5839151175) (lf 5839151175)) (lf 1144050111280365782))) (node (node (node (lf 303109) (lf 3162391) (lf 303109) (lf 303109)) (node (lf 1026915284316102788) (lf 112160655638556) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8523341879) (lf 117661971955796) (lf 8523341879) (lf 8523341879)) (node (lf 778271) (lf 882806686598234144) (lf 778271) (lf 778271))) (node (node (lf 10537246853) (lf 3162439) (lf 10537246853) (lf 10537246853)) (node (lf 12684992677) (lf 7379517376979811090472) (lf 12684992677) (lf 12684992677)) (node (lf 7047028807) (lf 1130538756467507222) (lf 7047028807) (lf 7047028807)) (node (lf 7986798663) (lf 9076870031144286797860) (lf 7986798663) (lf 7986798663))) (node (node (lf 117108257235077) (lf 3408255) (lf 117108257235077) (lf 117108257235077)) (node (lf 99517816152213) (lf 6715425586424339398702) (lf 99517816152213) (lf 99517816152213)) (node (lf 7449665551) (lf 1062958374113345606) (lf 7449665551) (lf 7449665551)) (lf 139654017663206)) (node (node (lf 12349284500) (lf 112160387203096) (lf 12349284500) (lf 12349284500)) (node (lf 11511056563710483300376) (lf 109963377180726) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1108003719927611542) (lf 9076870017950147264524) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 114852565098911132447113276))) (node (node (node (lf 122887) (lf 3195173) (lf 122887) (lf 122887)) (node (lf 1035923583082487942) (lf 9372080982320913285148) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 35738222010401) (lf 138553498501216) (lf 35738222010401) (lf 35738222010401)) (node (lf 106390194929471084095471648) (lf 1062958370958917664) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 10671480971) (lf 3178841) (lf 10671480971) (lf 10671480971)) (node (lf 11142328850567594852366) (lf 117659019165736) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 127556839325892) (lf 135250333057056) (lf 127556839325892) (lf 127556839325892)) (node (lf 1621353597059760168) (lf 9445804913718660546598) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 30238650327059) (lf 6420178589958019465240) (lf 30238650327059) (lf 30238650327059)) (node (lf 9002839869819446395028) (lf 9371810776238875213870) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839167571) (lf 1130538761970434152) (lf 5839167571) (lf 5839167571)) (lf 9224480056519836713138)) (node (node (lf 85837127663780156267462668) (lf 9372080980121890029592) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 499763) (lf 138550679928886) (lf 499763) (lf 499763)) (node (lf 1007709) (lf 8560172033800502018062) (lf 1007709) (lf 1007709)) (lf 115457101795695841518534718))) (node (node (node (lf 4899282969) (lf 3457327) (lf 4899282969) (lf 4899282969)) (node (lf 128104447402149) (lf 98966650126366) (lf 128104447402149) (lf 128104447402149)) (node (lf 11953940561512800755716) (lf 1130533258238197772) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1990887) (lf 1153052355081388064) (lf 1990887) (lf 1990887))) (node (node (lf 5570207763) (lf 3195235) (lf 5570207763) (lf 5570207763)) (node (lf 1581231) (lf 98967589650476) (lf 1581231) (lf 1581231)) (node (lf 51132727140365) (lf 1044926383417786406) (lf 51132727140365) (lf 51132727140365)) (node (lf 15906726059) (lf 8781695121958818873412) (lf 15906726059) (lf 15906726059))) (node (node (lf 100615985488019) (lf 7895981166252251250712) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107957911) (lf 139649654702126) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327135043605) (lf 1153052355081388059) (lf 64327135043605) (lf 64327135043605)) (lf 1135041812513849524)) (node (node (lf 122606218043535) (lf 7084324429206577840156) (lf 122606218043535) (lf 122606218043535)) (node (lf 1400987) (lf 1572928) (lf 1400987) (lf 1400987)) (node (lf 1663131) (lf 7674584206371291693076) (lf 1663131) (lf 1663131)) (lf 141304358772929)))) (node (node (node (node (lf 155659) (lf 3227913) (lf 155659) (lf 155659)) (node (lf 29140078370853) (lf 7822239228152575868956) (lf 29140078370853) (lf 29140078370853)) (node (lf 16980091061) (lf 116561923440716) (lf 16980091061) (lf 16980091061)) (node (lf 16980353229) (lf 1062939679260966944) (lf 16980353229) (lf 16980353229))) (node (node (lf 24740957888517) (lf 3408193) (lf 24740957888517) (lf 24740957888517)) (node (lf 59926403964941) (lf 1294366) (lf 59926403964941) (lf 59926403964941)) (node (lf 126458200129735) (lf 1130531059751780372) (lf 126458200129735) (lf 126458200129735)) (node (lf 15906676901) (lf 8560226089090658467876) (lf 15906676901) (lf 15906676901))) (node (node (lf 83418980840614172431630340) (lf 3449251) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33538930286629) (lf 116559775957036) (lf 33538930286629) (lf 33538930286629)) (node (lf 8117504253868195217548) (lf 1153059505665212472) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1135037413930598572) (lf 9076897092324469669996) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 3825410069) (lf 100065759117336) (lf 3825410069) (lf 3825410069)) (node (lf 35737953558581) (lf 117659824472116) (lf 35737953558581) (lf 35737953558581)) (node (lf 47834326425623) (lf 7231862344203410636812) (lf 47834326425623) (lf 47834326425623)) (lf 1144050110474928310))) (node (node (node (lf 4630618117) (lf 3391773) (lf 4630618117) (lf 4630618117)) (node (lf 30239724216359) (lf 116558702215196) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953575607) (lf 138552693194836) (lf 12953575607) (lf 12953575607)) (node (lf 15101321375) (lf 1071957873766367264) (lf 15101321375) (lf 15101321375))) (node (node (lf 13758603405) (lf 3342663) (lf 13758603405) (lf 13758603405)) (node (lf 15906218125) (lf 7822320299542938452008) (lf 15906218125) (lf 15906218125)) (node (lf 598085) (lf 101165472088096) (lf 598085) (lf 598085)) (node (lf 16577798375) (lf 8781478932684030279718) (lf 16577798375) (lf 16577798375))) (node (node (lf 117110136348821) (lf 3539327) (lf 117110136348821) (lf 117110136348821)) (node (lf 103916265447573) (lf 7084369475098456277038) (lf 103916265447573) (lf 103916265447573)) (node (lf 12322920488879407022094) (lf 1130538759688732742) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 139654017630382)) (node (node (lf 221203) (lf 9371900836136794882072) (lf 221203) (lf 221203)) (node (lf 106115288719513) (lf 112162400469046) (lf 106115288719513) (lf 106115288719513)) (node (lf 5839167513) (lf 936826793187606542) (lf 5839167513) (lf 5839167513)) (lf 141304224653501))) (node (node (node (lf 1543626759) (lf 3326245) (lf 1543626759) (lf 1543626759)) (node (lf 31338833174565) (lf 7527028273677414498334) (lf 31338833174565) (lf 31338833174565)) (node (lf 96718788228421268288241696) (lf 2080894) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 140752589668572) (lf 1062963868517138464) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 11745353871) (lf 3359067) (lf 11745353871) (lf 11745353871)) (node (lf 12819226791) (lf 138549740404776) (lf 12819226791) (lf 12819226791)) (node (lf 614411) (lf 140754333728800) (lf 614411) (lf 614411)) (node (lf 1621353596925313064) (lf 8781587028970692018232) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 84023517438318590189256710) (lf 7895918115857467949080) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 31339772796967) (lf 112161863598126) (lf 31339772796967) (lf 31339772796967)) (node (lf 16309199059) (lf 1130534364192292972) (lf 16309199059) (lf 16309199059)) (lf 13724936101522781667380)) (node (node (lf 990878240020267148) (lf 86871887822876) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 417835) (lf 7822338327135587500096) (lf 417835) (lf 417835)) (node (lf 1810643) (lf 9445777878926756741134) (lf 1810643) (lf 1810643)) (lf 9445881521099734106334))) (node (node (node (lf 9740205152083657146372) (lf 3391797) (lf 9740205152083657146372) (lf 9740205152083657146372)) (node (lf 12416524453) (lf 9371765731446508404766) (lf 12416524453) (lf 12416524453)) (node (lf 112713432342661) (lf 85221680873486) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315726437) (lf 6789149506826970382372) (lf 7315726437) (lf 7315726437))) (node (node (lf 12013707411) (lf 3211625) (lf 12013707411) (lf 12013707411)) (node (lf 105564794618024) (lf 7896026213243641315372) (lf 105564794618024) (lf 105564794618024)) (node (lf 100344237589254090412032012) (lf 1130533259983028262) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9224444023324234301610) (lf 9076861041537218084932) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 118209782210711) (lf 9371720692151699734552) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802505339063) (lf 100067638165556) (lf 135802505339063) (lf 135802505339063)) (node (lf 134704470319253) (lf 1153059509825962102) (lf 134704470319253) (lf 134704470319253)) (lf 2023543)) (node (node (lf 999903581552459918) (lf 9297933718055750565916) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1548349) (lf 139650862661696) (lf 1548349) (lf 1548349)) (node (lf 6510321741) (lf 9076870022348193775636) (lf 6510321741) (lf 6510321741)) (lf 1157564759124213952)))) (node (node (node (node (lf 1204357) (lf 3195149) (lf 1204357) (lf 1204357)) (node (lf 99517413531813) (lf 7896071240443822080028) (lf 99517413531813) (lf 99517413531813)) (node (lf 9298023808193998979228) (lf 117661435084876) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6510338135) (lf 828753594659684384) (lf 6510338135) (lf 6510338135))) (node (node (lf 9887797121270128132100) (lf 3522881) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11068532865973856059428) (lf 139648580960286) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 126458200121478) (lf 1153059503249293332) (lf 126458200121478) (lf 126458200121478)) (node (lf 1892455) (lf 9076734923155465437220) (lf 1892455) (lf 1892455))) (node (node (lf 117108257235091) (lf 3391869) (lf 117108257235091) (lf 117108257235091)) (node (lf 64324987297813) (lf 117659287601196) (lf 64324987297813) (lf 64324987297813)) (node (lf 8707854109071898083468) (lf 1130533261996294212) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135037413527748780) (lf 9445840982098098176110) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 270361) (lf 7896071238244798824472) (lf 270361) (lf 270361)) (node (lf 35737953558553) (lf 139650057355316) (lf 35737953558553) (lf 35737953558553)) (node (lf 118211661586583) (lf 8781478918390379118604) (lf 118211661586583) (lf 118211661586583)) (lf 2072827))) (node (node (node (lf 10000375941) (lf 3522845) (lf 10000375941) (lf 10000375941)) (node (lf 10847144907794660253702) (lf 117658213859356) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12819292335) (lf 9372081013107238862932) (lf 12819292335) (lf 12819292335)) (node (lf 1843297) (lf 936856480001851424) (lf 1843297) (lf 1843297))) (node (node (lf 112711552835717) (lf 3490125) (lf 112711552835717) (lf 112711552835717)) (node (lf 1433647) (lf 9298059825442386935848) (lf 1433647) (lf 1433647)) (node (lf 7047094345) (lf 108859906113568) (lf 7047094345) (lf 7047094345)) (node (lf 16040911047) (lf 8707745999584586399782) (lf 16040911047) (lf 16040911047))) (node (node (lf 7822230220957885309074) (lf 6420169582758764707864) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 134702591025301) (lf 100067235512366) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510223437) (lf 1130533262801600592) (lf 6510223437) (lf 6510223437)) (lf 7852679251)) (node (node (lf 1269899) (lf 9371909843336049639448) (lf 1269899) (lf 1269899)) (node (lf 106115288604825) (lf 116560447045686) (lf 106115288604825) (lf 106115288604825)) (node (lf 6510256153) (lf 1152999578522615822) (lf 6510256153) (lf 6510256153)) (lf 9445872513900345000124))) (node (node (node (lf 4765048839) (lf 3326247) (lf 4765048839) (lf 4765048839)) (node (lf 57728185999399) (lf 94568603549726) (lf 57728185999399) (lf 57728185999399)) (node (lf 12953575609) (lf 1130484879725854732) (lf 12953575609) (lf 12953575609)) (node (lf 843877) (lf 1062977062656868384) (lf 843877) (lf 843877))) (node (node (lf 1171597) (lf 3539291) (lf 1171597) (lf 1171597)) (node (lf 16040583343) (lf 6715398563727063498796) (lf 16040583343) (lf 16040583343)) (node (lf 128656552321162) (lf 1044925283906158628) (lf 128656552321162) (lf 128656552321162)) (node (lf 1049465172316979368) (lf 9445831945212029468728) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 100615582834835) (lf 7084306412609045069848) (lf 100615582834835) (lf 100615582834835)) (node (lf 65424767508503) (lf 116559910174766) (lf 65424767508503) (lf 65424767508503)) (node (lf 1089988771796639890) (lf 1108015261108060268) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 139104664576181)) (node (node (lf 1302559) (lf 7084306414808068325404) (lf 1302559) (lf 1302559)) (node (lf 1548459) (lf 7896161332227578953792) (lf 1548459) (lf 1548459)) (node (lf 1827027) (lf 9445804900524521013262) (lf 1827027) (lf 1827027)) (lf 9408965512754617893054))) (node (node (node (lf 1006739467) (lf 3424567) (lf 1006739467) (lf 1006739467)) (node (lf 1044936279962468516) (lf 109961766567966) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 117111747289221) (lf 1130512367651176462) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852630117) (lf 8707610890496253411364) (lf 7852630117) (lf 7852630117))) (node (node (lf 7748434236364146507923) (lf 3244397) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11289920813158069854226) (lf 7527136367765052981292) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 100344827939109294114897932) (lf 1130538757541249062) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792233005) (lf 9076843028238220197958) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7896026202252887867526) (lf 7822203197156533583896) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 100617327796375) (lf 105565196386356) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704470204565) (lf 666609712812425228) (lf 134704470204565) (lf 134704470204565)) (lf 13798700558169410289718)) (node (node (lf 53328528793629) (lf 7379481341585722294300) (lf 53328528793629) (lf 53328528793629)) (node (lf 8389140541) (lf 116561655005256) (lf 8389140541) (lf 8389140541)) (node (lf 8389369941) (lf 1107967979624333334) (lf 8389369941) (lf 8389369941)) (lf 3162371)))) (node (node (node (node (lf 80273610948740) (lf 3490067) (lf 80273610948740) (lf 80273610948740)) (node (lf 99517413499013) (lf 9371810766343270563868) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592287) (lf 139651667968076) (lf 4362592287) (lf 4362592287)) (node (lf 778327) (lf 1044926379994693664) (lf 778327) (lf 778327))) (node (node (lf 13758472331) (lf 3227973) (lf 13758472331) (lf 13758472331)) (node (lf 11611234445) (lf 95668786282536) (lf 11611234445) (lf 11611234445)) (node (lf 5436416071) (lf 1130511268676403222) (lf 5436416071) (lf 5436416071)) (node (lf 7047274535) (lf 9003056033251550101540) (lf 7047274535) (lf 7047274535))) (node (node (lf 86321931657349) (lf 3506557) (lf 86321931657349) (lf 86321931657349)) (node (lf 93091568025198314593222676) (lf 138550008840236) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6376005647) (lf 1153059506470518852) (lf 6376005647) (lf 6376005647)) (lf 8523735143)) (node (node (lf 10268885140) (lf 109961363914776) (lf 10268885140) (lf 10268885140)) (node (lf 31339638497305) (lf 105565330604086) (lf 31339638497305) (lf 31339638497305)) (node (lf 135804116066455) (lf 8781695091172493295628) (lf 135804116066455) (lf 135804116066455)) (lf 2072701))) (node (node (node (lf 13221666949) (lf 3473695) (lf 13221666949) (lf 13221666949)) (node (lf 100617059360903) (lf 138548935098396) (lf 100617059360903) (lf 100617059360903)) (node (lf 17114325167) (lf 138552827412566) (lf 17114325167) (lf 17114325167)) (node (lf 8657838161) (lf 1107993268392067104) (lf 8657838161) (lf 8657838161))) (node (node (lf 25840603750411) (lf 3539279) (lf 25840603750411) (lf 25840603750411)) (node (lf 61027123585063) (lf 7896161319033439420456) (lf 61027123585063) (lf 61027123585063)) (node (lf 128107132035271) (lf 129752774836256) (lf 128107132035271) (lf 128107132035271)) (node (lf 15503777959) (lf 9445777892120896274470) (lf 15503777959) (lf 15503777959))) (node (node (lf 1237015) (lf 85772107743256) (lf 1237015) (lf 1237015)) (node (lf 134702322458773) (lf 7822284274044454305838) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101206733) (lf 1062977065811017832) (lf 15101206733) (lf 15101206733)) (lf 16443662547)) (node (node (lf 33537050976269) (lf 138548666662936) (lf 33537050976269) (lf 33537050976269)) (node (lf 833265998702641304) (lf 9371909859828724056118) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1549291054145536024) (lf 6789149494732342476814) (lf 1549291054145536024) (lf 1549291054145536024)) (lf 70927023792239))) (node (node (node (lf 11208417415) (lf 3506477) (lf 11208417415) (lf 11208417415)) (node (lf 7046766629) (lf 95668115193886) (lf 7046766629) (lf 7046766629)) (node (lf 1613893) (lf 1130512367516958732) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 1071986461069115424) (lf 1892581) (lf 1892581))) (node (node (lf 13959807116) (lf 3490145) (lf 13959807116) (lf 13959807116)) (node (lf 131403384938639) (lf 9297942734051098345516) (lf 131403384938639) (lf 131403384938639)) (node (lf 42336231399437) (lf 1130504672680280102) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925227) (lf 8781541999571487998020) (lf 1925227) (lf 1925227))) (node (node (lf 118208171548823) (lf 6420241640352802766872) (lf 118208171548823) (lf 118208171548823)) (node (lf 93694038668630720082395158) (lf 117659421818926) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327135158293) (lf 1130537662861443182) (lf 64327135158293) (lf 64327135158293)) (lf 139104664330421)) (node (node (lf 86441664369572614550798358) (lf 92369446043676) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564843) (lf 117660629778496) (lf 1564843) (lf 1564843)) (node (lf 1728715) (lf 1071938082556870676) (lf 1728715) (lf 1728715)) (lf 70927023611969))) (node (node (node (lf 13624254603) (lf 3309881) (lf 13624254603) (lf 13624254603)) (node (lf 11611234443) (lf 112160789856286) (lf 11611234443) (lf 11611234443)) (node (lf 1026932878649892996) (lf 1130538755930636302) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7852564517) (lf 7231952429390097743908) (lf 7852564517) (lf 7852564517))) (node (node (lf 46732801122323) (lf 3195253) (lf 46732801122323) (lf 46732801122323)) (node (lf 12282388627) (lf 105564659515436) (lf 12282388627) (lf 12282388627)) (node (lf 112713566560397) (lf 1130517868027969592) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127639757) (lf 9003074071839315427408) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1677910037) (lf 9297942723055982067736) (lf 1677910037) (lf 1677910037)) (node (lf 135801968320663) (lf 109963242962996) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098995421161226388) (lf 828739301008474124) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 140204310323415)) (node (node (lf 35736342732825) (lf 95667980976156) (lf 35736342732825) (lf 35736342732825)) (node (lf 4094009373) (lf 123158724870216) (lf 4094009373) (lf 4094009373)) (node (lf 8389369885) (lf 8781478923887937257494) (lf 8389369885) (lf 8389369885)) (lf 3260675))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 155653) (lf 155653)) (node (lf 10625756950164884652056) (lf 98966515908636) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 16980123837) (lf 139651399532616) (lf 16980123837) (lf 16980123837)) (node (lf 14832804045) (lf 882795691481792544) (lf 14832804045) (lf 14832804045))) (node (node (lf 1155085) (lf 3522875) (lf 1155085) (lf 1155085)) (node (lf 1053937981860438154) (lf 117658348077086) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 12027736550504451858438) (lf 1130511268542185492) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15638241445) (lf 9002839860469435924516) (lf 15638241445) (lf 15638241445))) (node (node (lf 46732801187861) (lf 3277175) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339638579221) (lf 109962706092076) (lf 31339638579221) (lf 31339638579221)) (node (lf 130306960629957) (lf 1130537659237564472) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307497500845) (lf 9003074085033454960744) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 204823) (lf 9297969744653746339864) (lf 204823) (lf 204823)) (node (lf 9076653869361651826838) (lf 7896161325630509187124) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7986667591) (lf 1062926485121400844) (lf 7986667591) (lf 7986667591)) (lf 1144050111280365750))) (node (node (node (lf 565253) (lf 3277079) (lf 565253) (lf 565253)) (node (lf 1026919682362613892) (lf 112160655638556) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 4228243487) (lf 9298122900026426048596) (lf 4228243487) (lf 4228243487)) (node (lf 8523603999) (lf 891813885987192864) (lf 8523603999) (lf 8523603999))) (node (node (lf 11610988677) (lf 3211591) (lf 11610988677) (lf 11610988677)) (node (lf 11611185293) (lf 100066832859176) (lf 11611185293) (lf 11611185293)) (node (lf 57729796874309) (lf 1153059503383511062) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798631) (lf 7231952430489609371686) (lf 7986798631) (lf 7986798631))) (node (node (lf 117110136316053) (lf 3441023) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702322573477) (lf 98967723868206) (lf 134702322573477) (lf 134702322573477)) (node (lf 12322920488879407054918) (lf 1130533262130511942) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 1144045712696983726)) (node (node (lf 1269787) (lf 9298077831044803428376) (lf 1269787) (lf 1269787)) (node (lf 106115288719541) (lf 109963377180726) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108007568553853078) (lf 9445804899425009385484) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 141304224719085))) (node (node (node (lf 188423) (lf 3227941) (lf 188423) (lf 188423)) (node (lf 1035927981128999046) (lf 6420223629252828135454) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 70922862534689) (lf 139653010145376) (lf 70922862534689) (lf 70922862534689)) (node (lf 141302345490641) (lf 1107994367903711264) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 11745222795) (lf 3211609) (lf 11745222795) (lf 11745222795)) (node (lf 11745452199) (lf 9371909852132142661672) (lf 11745452199) (lf 11745452199)) (node (lf 127557309112518) (lf 135248185573408) (lf 127557309112518) (lf 127557309112518)) (node (lf 13282128667113555558440) (lf 8707746009480191049784) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 47832446984211) (lf 6641539518842936737816) (lf 47832446984211) (lf 47832446984211)) (node (lf 9002857884217955877012) (lf 7527172397661583638574) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5704933395) (lf 1153059508886437992) (lf 5704933395) (lf 5704933395)) (lf 2007157)) (node (node (lf 103914386137229) (lf 6198817663272125448220) (lf 103914386137229) (lf 103914386137229)) (node (lf 499755) (lf 139650191573046) (lf 499755) (lf 499755)) (node (lf 1007711) (lf 8707908115977032499214) (lf 1007711) (lf 1007711)) (lf 141304358953199))) (node (node (node (lf 1188972293469028356) (lf 3506479) (lf 1188972293469028356) (lf 1188972293469028356)) (node (lf 12416524455) (lf 98966650126366) (lf 12416524455) (lf 12416524455)) (node (lf 11953940565910847266820) (lf 1130537656284774412) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1990891) (lf 1108019656671526944) (lf 1990891) (lf 1990891))) (node (node (lf 5570453523) (lf 3309923) (lf 5570453523) (lf 5570453523)) (node (lf 1417385) (lf 98967589650476) (lf 1417385) (lf 1417385)) (node (lf 59928820162573) (lf 1044926381270302758) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943819) (lf 9076843027138708570180) (lf 16040943819) (lf 16040943819))) (node (node (lf 118208171532435) (lf 94568200896536) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802102669491) (lf 138550143057966) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974726246480931749908) (lf 1130538762775740532) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1103514964915290292)) (node (node (lf 855771350710796430) (lf 7895981168451274506268) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 2056363) (lf 138551351017536) (lf 2056363) (lf 2056363)) (node (lf 9224371956932425629850) (lf 8781478922788425629716) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141304224555201)))) (node (node (node (node (lf 1161938600137375748) (lf 3260681) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 10773132750418941878276) (lf 7896026204447548293148) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 12684992669) (lf 9298113888429124780108) (lf 12684992669) (lf 12684992669)) (node (lf 14832738461) (lf 1071946878649925664) (lf 14832738461) (lf 14832738461))) (node (node (lf 42334217805837) (lf 3440961) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538124849165) (lf 138549069316126) (lf 33538124849165) (lf 33538124849165)) (node (lf 117661167575174) (lf 1062934734143586324) (lf 117661167575174) (lf 117661167575174)) (node (lf 16443547845) (lf 8707800041680603316260) (lf 16443547845) (lf 16443547845))) (node (node (lf 83418980840616371656237060) (lf 3187075) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 31339638464533) (lf 116559775957036) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707800064226900869260) (lf 1130512371275055172) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1067481769849749676) (lf 9445831973799331790956) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 204821) (lf 9297978751853001097240) (lf 204821) (lf 204821)) (node (lf 31339772813353) (lf 1474612) (lf 31339772813353) (lf 31339772813353)) (node (lf 65426781003799) (lf 7674584201973245181964) (lf 65426781003799) (lf 65426781003799)) (lf 9372058511608756486326))) (node (node (node (lf 2483200005) (lf 3440925) (lf 2483200005) (lf 2483200005)) (node (lf 30239724199943) (lf 9298113862040845713436) (lf 30239724199943) (lf 30239724199943)) (node (lf 12953575599) (lf 139652204838996) (lf 12953575599) (lf 12953575599)) (node (lf 17114587351) (lf 1107986671322202144) (lf 17114587351) (lf 17114587351))) (node (node (lf 13758734477) (lf 3375437) (lf 13758734477) (lf 13758734477)) (node (lf 103915460010125) (lf 7896107275837910876200) (lf 103915460010125) (lf 103915460010125)) (node (lf 7047028805) (lf 138001057775648) (lf 7047028805) (lf 7047028805)) (node (lf 15638257863) (lf 9002839861568947552294) (lf 15638257863) (lf 15638257863))) (node (node (lf 117110136283269) (lf 5829873772398985314328) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702859493557) (lf 7822239238048180518958) (lf 134702859493557) (lf 134702859493557)) (node (lf 12322920488879004368910) (lf 1153059506604736582) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 1144045712696983726)) (node (node (lf 1286299) (lf 117657945423896) (lf 1286299) (lf 1286299)) (node (lf 101717107875993) (lf 112162400469046) (lf 101717107875993) (lf 101717107875993)) (node (lf 6510272585) (lf 1044913185855111182) (lf 6510272585) (lf 6510272585)) (lf 139104664527037))) (node (node (node (lf 2617368583) (lf 3162407) (lf 2617368583) (lf 2617368583)) (node (lf 2751782949) (lf 92369580261406) (lf 2751782949) (lf 2751782949)) (node (lf 11806492703664705601568) (lf 139654889193596) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1153045214564942032) (lf 1071971067906097184) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 96217938911371) (lf 3391835) (lf 96217938911371) (lf 96217938911371)) (node (lf 11745419407) (lf 139649252048936) (lf 11745419407) (lf 11745419407)) (node (lf 15772262603) (lf 747687708499165220) (lf 15772262603) (lf 15772262603)) (node (lf 128108474212521) (lf 9445669815625443835960) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 84023517546404981246148614) (lf 86871619387416) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638441930791) (lf 112161863598126) (lf 34638441930791) (lf 34638441930791)) (node (lf 14295916691) (lf 1099008061853302892) (lf 14295916691) (lf 14295916691)) (lf 13724904574675183108148)) (node (node (lf 990895282651873428) (lf 9297870667660967264284) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 94905178124558540946620442) (lf 7896125303430559924288) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810635) (lf 8781713106670514438158) (lf 1810635) (lf 1810635)) (lf 9445881521099734106302))) (node (node (node (lf 1188989886728962054) (lf 3424565) (lf 1188989886728962054) (lf 1188989886728962054)) (node (lf 15637749925) (lf 105563719991326) (lf 15637749925) (lf 15637749925)) (node (lf 117111478853765) (lf 137998239006734) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852597349) (lf 7231871364596804927524) (lf 7852597349) (lf 7852597349))) (node (node (lf 14161191059) (lf 3260777) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 100067101294636) (lf 1466419) (lf 1466419)) (node (lf 100344827885064449117683724) (lf 1071947981182058534) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1941613) (lf 8560226107782356140102) (lf 1941613) (lf 1941613))) (node (node (lf 6715326495144419672198) (lf 6641611576436974796824) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107859607) (lf 9371765743541136310324) (lf 101717107859607) (lf 101717107859607)) (node (lf 134705007206597) (lf 8559928838321111941132) (lf 134705007206597) (lf 134705007206597)) (lf 65428660084791)) (node (node (lf 8191210140077751713934) (lf 9371720694350722990108) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362575925) (lf 7822338331533634011208) (lf 4362575925) (lf 4362575925)) (node (lf 8389402717) (lf 828744798566613014) (lf 8389402717) (lf 8389402717)) (lf 1157564759124213952)))) (node (node (node (node (lf 1138823) (lf 3244301) (lf 1138823) (lf 1138823)) (node (lf 125905692598437) (lf 105563585773596) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564735) (lf 9371909871923351961676) (lf 1564735) (lf 1564735)) (node (lf 794719) (lf 882796790993436704) (lf 794719) (lf 794719))) (node (node (lf 9887797121271134789636) (lf 3547567) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 11068532865973856059404) (lf 7822194198753371848744) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1646665) (lf 85222217744406) (lf 1646665) (lf 1646665)) (node (lf 7449944167) (lf 9445669804630327558180) (lf 7449944167) (lf 7449944167))) (node (node (lf 99516339626131) (lf 3416479) (lf 99516339626131) (lf 99516339626131)) (node (lf 93089501971846011145191444) (lf 117659287601196) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5436432455) (lf 1130534361507938372) (lf 5436432455) (lf 5436432455)) (lf 1957999)) (node (node (lf 466969) (lf 105563317338136) (lf 466969) (lf 466969)) (node (lf 31339772715033) (lf 9372080995515052818484) (lf 31339772715033) (lf 31339772715033)) (node (lf 135804116164759) (lf 8560172032700990390284) (lf 135804116164759) (lf 135804116164759)) (lf 2089211))) (node (node (node (lf 11074117765) (lf 3359007) (lf 11074117765) (lf 11074117765)) (node (lf 10847144912192706764806) (lf 9371909845535072895004) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 12819292319) (lf 1753174) (lf 12819292319) (lf 12819292319)) (node (lf 6510338129) (lf 1044942872669356064) (lf 6510338129) (lf 6510338129))) (node (node (lf 112711552966797) (lf 3359055) (lf 112711552966797) (lf 112711552966797)) (node (lf 25841409253391) (lf 9371846801737359360040) (lf 25841409253391) (lf 25841409253391)) (node (lf 860233) (lf 138001997414432) (lf 860233) (lf 860233)) (node (lf 16040911015) (lf 8781587019075087368230) (lf 16040911015) (lf 16040911015))) (node (node (lf 7822230218758660702340) (lf 7084252369413516525592) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103915996881045) (lf 9297978763947629002798) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510223433) (lf 1130534362313244752) (lf 6510223433) (lf 6510223433)) (lf 7852679219)) (node (node (lf 1286173) (lf 123155503644696) (lf 1286173) (lf 1286173)) (node (lf 7084382990303170461848) (lf 9371900852629469298742) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 5704851481) (lf 6789140487533087719438) (lf 5704851481) (lf 5704851481)) (lf 9445872513899808129212))) (node (node (node (lf 10134610055) (lf 3375405) (lf 10134610055) (lf 10134610055)) (node (lf 7046766631) (lf 94568603549726) (lf 7046766631) (lf 7046766631)) (node (lf 12953559225) (lf 85221546655756) (lf 12953559225) (lf 12953559225)) (node (lf 942181) (lf 1071984262045827104) (lf 942181) (lf 942181))) (node (node (lf 14026924173) (lf 3318163) (lf 14026924173) (lf 14026924173)) (node (lf 16040452239) (lf 7084333445201925619756) (lf 16040452239) (lf 16040452239)) (node (lf 1679437) (lf 1130531060825522212) (lf 1679437) (lf 1679437)) (node (lf 1049465172316979368) (lf 7674737355146901635140) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 118207768879251) (lf 7379454317788934766616) (lf 118207768879251) (lf 118207768879251)) (node (lf 65424633258023) (lf 116559910174766) (lf 65424633258023) (lf 65424633258023)) (node (lf 1744981) (lf 1108015258960576620) (lf 1744981) (lf 1744981)) (lf 134706483601589)) (node (node (lf 18144022421519) (lf 7527028272577902870556) (lf 18144022421519) (lf 18144022421519)) (node (lf 1548443) (lf 116561118134336) (lf 1548443) (lf 1548443)) (node (lf 1827019) (lf 675621310113693716) (lf 1827019) (lf 1827019)) (lf 2105473))) (node (node (node (lf 2885804043) (lf 3178809) (lf 2885804043) (lf 2885804043)) (node (lf 1400875) (lf 109961766567966) (lf 1400875) (lf 1400875)) (node (lf 125908377182341) (lf 1130531059349127182) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315693637) (lf 8781397866791225835556) (lf 7315693637) (lf 7315693637))) (node (node (lf 1220629) (lf 3285391) (lf 1220629) (lf 1220629)) (node (lf 12282405043) (lf 7822284272944942678060) (lf 12282405043) (lf 12282405043)) (node (lf 114912724082885) (lf 1153059504457252902) (lf 114912724082885) (lf 114912724082885)) (node (lf 13429788191944845590604) (lf 9076861042636729712710) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 7896026205551489900678) (lf 7895990173451506008088) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135801968418983) (lf 105565196386356) (lf 135801968418983) (lf 135801968418983)) (node (lf 1098999269653364932) (lf 8559955859918876213260) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 140204310421719)) (node (node (lf 35736342749209) (lf 7527055294175667142684) (lf 35736342749209) (lf 35736342749209)) (node (lf 4094074925) (lf 116561655005256) (lf 4094074925) (lf 4094074925)) (node (lf 6241820701) (lf 1153003976569126934) (lf 6241820701) (lf 6241820701)) (lf 3187075)))) (node (node (node (node (lf 1089541) (lf 3522835) (lf 1089541) (lf 1089541)) (node (lf 125906229502117) (lf 109961632350236) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523358271) (lf 138552156323916) (lf 8523358271) (lf 8523358271)) (node (lf 8523604055) (lf 1071947978161569824) (lf 8523604055) (lf 8523604055))) (node (node (lf 95118293049483) (lf 3260741) (lf 95118293049483) (lf 95118293049483)) (node (lf 15906218155) (lf 95668786282536) (lf 15906218155) (lf 15906218155)) (node (lf 5436416071) (lf 1130531059885998102) (lf 5436416071) (lf 5436416071)) (node (lf 7986864231) (lf 9445777891021384646692) (lf 7986864231) (lf 7986864231))) (node (node (lf 99516339658901) (lf 3539325) (lf 99516339658901) (lf 99516339658901)) (node (lf 101716973740197) (lf 139649520484396) (lf 101716973740197) (lf 101716973740197)) (node (lf 7449747471) (lf 1130517868967493702) (lf 7449747471) (lf 7449747471)) (lf 8523735087)) (node (node (lf 101165338640532) (lf 7822338305145354944536) (lf 101165338640532) (lf 101165338640532)) (node (lf 35737953443865) (lf 105565330604086) (lf 35737953443865) (lf 35737953443865)) (node (lf 1108007568553951430) (lf 8781713105571002810380) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 70926889558125))) (node (node (node (lf 13221798021) (lf 3490079) (lf 13221798021) (lf 13221798021)) (node (lf 127005338427527) (lf 139648446742556) (lf 127005338427527) (lf 127005338427527)) (node (lf 17114325151) (lf 139652339056726) (lf 17114325151) (lf 17114325151)) (node (lf 6510223393) (lf 1153029265336860704) (lf 6510223393) (lf 6510223393))) (node (node (lf 3154239499) (lf 3162451) (lf 3154239499) (lf 3154239499)) (node (lf 61026049777679) (lf 116559507521576) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107132035269) (lf 130852286480416) (lf 128107132035269) (lf 128107132035269)) (node (lf 9076870068535266164902) (lf 9003074048749571244070) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 30238650343447) (lf 9297861658262689251352) (lf 30238650343447) (lf 30238650343447)) (node (lf 6936804533563976614036) (lf 7896071250339426730030) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101206729) (lf 1130533264412213352) (lf 15101206729) (lf 15101206729)) (lf 16443662515)) (node (node (lf 85835946946058649289785356) (lf 139648178307096) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 864792845495894168) (lf 1490998) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1549291054011318296) (lf 8560117990604973473806) (lf 1549291054011318296) (lf 1549291054011318296)) (lf 115457138711704186634747966))) (node (node (node (lf 13355901063) (lf 3359023) (lf 13355901063) (lf 13355901063)) (node (lf 7046897705) (lf 9297942726354516951070) (lf 7046897705) (lf 7046897705)) (node (lf 46734412161093) (lf 1130517865075179532) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925349) (lf 1108015258624950304) (lf 1925349) (lf 1925349))) (node (node (lf 1204243) (lf 3514795) (lf 1204243) (lf 1204243)) (node (lf 8781505959233624260750) (lf 9371729710346070769708) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132727140421) (lf 1130511269750145062) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449976939) (lf 9076689904751377694788) (lf 7449976939) (lf 7449976939))) (node (node (lf 100615582834823) (lf 6641602569237720039448) (lf 100615582834823) (lf 100615582834823)) (node (lf 93696104730989123407855654) (lf 9371909855430677545006) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7852433477) (lf 1108016358136594459) (lf 7852433477) (lf 7852433477)) (lf 134705544077493)) (node (node (lf 86441664369572614550798350) (lf 9371702679952213475356) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2056383) (lf 117660629778496) (lf 2056383) (lf 2056383)) (node (lf 2056403) (lf 1098959680723746836) (lf 2056403) (lf 2056403)) (lf 70926889394241))) (node (node (node (lf 11476787339) (lf 3359035) (lf 11476787339) (lf 11476787339)) (node (lf 15772000427) (lf 7896161313535881281566) (lf 15772000427) (lf 15772000427)) (node (lf 1026937276696404100) (lf 698140415546802196) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 6778560549) (lf 7674674287159932289060) (lf 6778560549) (lf 6778560549))) (node (node (lf 29139004497941) (lf 3277173) (lf 29139004497941) (lf 29139004497941)) (node (lf 16308953267) (lf 9298023798844391161900) (lf 16308953267) (lf 16308953267)) (node (lf 130305886871693) (lf 1130531062167699512) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127639725) (lf 9076861048134287851600) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 31337759301653) (lf 9371729699350954491928) (lf 31337759301653) (lf 31337759301653)) (node (lf 7010591510958326464662) (lf 7822338320538517733428) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002017000365523092) (lf 882782497342226444) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 140204310323383)) (node (node (lf 53328528777241) (lf 9297942725255005323292) (lf 53328528777241) (lf 53328528777241)) (node (lf 8389107757) (lf 1638472) (lf 8389107757) (lf 8389107757)) (node (lf 15101305045) (lf 8781587010278994346006) (lf 15101305045) (lf 15101305045)) (lf 3293443))))) (node (node (node (node (node (lf 90119) (lf 3178761) (lf 90119) (lf 90119)) (node (lf 10625756967207516209176) (lf 9371756723147742019612) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12685058221) (lf 7896161338824648720460) (lf 12685058221) (lf 12685058221)) (node (lf 16980353237) (lf 936838887815544864) (lf 16980353237) (lf 16980353237))) (node (node (lf 24740957888523) (lf 3350935) (lf 24740957888523) (lf 24740957888523)) (node (lf 1417261) (lf 117658348077086) (lf 1417261) (lf 1417261)) (node (lf 127008023060679) (lf 1130512368053829652) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443613413) (lf 7674728330355460833316) (lf 16443613413) (lf 16443613413))) (node (node (lf 83417800140907063963435012) (lf 3309943) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 29140480991253) (lf 112161729380396) (lf 29140480991253) (lf 29140480991253)) (node (lf 130305886822541) (lf 1107986671322202139) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127393965) (lf 9076861061328427384936) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3825410071) (lf 9371756720948718764056) (lf 3825410071) (lf 3825410071)) (node (lf 9076653868811560468630) (lf 116560312827956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5839052823) (lf 1071933684510359564) (lf 5839052823) (lf 5839052823)) (lf 1144050111280234678))) (node (node (node (lf 1409392645) (lf 3326231) (lf 1409392645) (lf 1409392645)) (node (lf 1026919682631049348) (lf 7896161312436369653788) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8523341871) (lf 9371909876321398472788) (lf 8523341871) (lf 8523341871)) (node (lf 15101321431) (lf 936849882931986464) (lf 15101321431) (lf 15101321431))) (node (node (lf 13758472325) (lf 3260743) (lf 13758472325) (lf 13758472325)) (node (lf 15906218149) (lf 105564391079976) (lf 15906218149) (lf 15906218149)) (node (lf 5436416069) (lf 90170355646496) (lf 5436416069) (lf 5436416069)) (node (lf 6912794663) (lf 8560118003799113007142) (lf 6912794663) (lf 6912794663))) (node (node (lf 99516339626117) (lf 3473791) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702322573461) (lf 98967723868206) (lf 134702322573461) (lf 134702322573461)) (node (lf 12322848423588385046542) (lf 1130534361642156102) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 131407344877742)) (node (node (lf 237595) (lf 116558433779736) (lf 237595) (lf 237595)) (node (lf 101717107974313) (lf 7822338321638029361206) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510272597) (lf 8559955861018387841038) (lf 6510272597) (lf 6510272597)) (lf 141304224719037))) (node (node (node (lf 319495) (lf 3260709) (lf 319495) (lf 319495)) (node (lf 1035927981531652230) (lf 6715371534432717832222) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 11806208975238779568160) (lf 139653010145376) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 141302345474257) (lf 1153030364848504864) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 10671480967) (lf 3277145) (lf 10671480967) (lf 10671480967)) (node (lf 11745452175) (lf 123156577386536) (lf 11745452175) (lf 11745452175)) (node (lf 127557309112516) (lf 138005219033120) (lf 127557309112516) (lf 127557309112516)) (node (lf 13282128667113555558440) (lf 8781532985775163473976) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 47832447049751) (lf 6715326495137909162008) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857885867424645268) (lf 109962840309806) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12470512451469814947858) (lf 1071986461069115419) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 68727329415253)) (node (node (lf 121506572181645) (lf 7084261378811794538524) (lf 121506572181645) (lf 121506572181645)) (node (lf 516147) (lf 7896107289032050409536) (lf 516147) (lf 516147)) (node (lf 104576584825608356753915930) (lf 8781695092272004923406) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 141304358953151))) (node (node (node (lf 1188989885655072772) (lf 3162419) (lf 1188989885655072772) (lf 1188989885655072772)) (node (lf 15637749927) (lf 100066161770526) (lf 15637749927) (lf 15637749927)) (node (lf 117111747322053) (lf 1130538755796418572) (lf 117111747322053) (lf 117111747322053)) (node (lf 133056612319460) (lf 1153055653616320544) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 82814444134824463330082835) (lf 3342691) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1581229) (lf 9297969755648862617644) (lf 1581229) (lf 1581229)) (node (lf 59928551661581) (lf 1130531060959739942) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943787) (lf 8781713136357328388164) (lf 16040943787) (lf 16040943787))) (node (node (lf 100615985488007) (lf 94568200896536) (lf 100615985488007) (lf 100615985488007)) (node (lf 105015777091751) (lf 139649654702126) (lf 105015777091751) (lf 105015777091751)) (node (lf 134704470319301) (lf 1153059509691744372) (lf 134704470319301) (lf 134704470319301)) (lf 9298262528114529304756)) (node (node (lf 999886538786652302) (lf 94568469331996) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 2056347) (lf 139650862661696) (lf 2056347) (lf 2056347)) (node (lf 1810525) (lf 8781713109969049321492) (lf 1810525) (lf 1810525)) (lf 141304291885280)))) (node (node (node (node (lf 1106053) (lf 3293449) (lf 1106053) (lf 1106053)) (node (lf 10773348923201055662084) (lf 100066027552796) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 16980091053) (lf 9371900864724097204300) (lf 16980091053) (lf 16980091053)) (node (lf 16980353181) (lf 1107975676205760544) (lf 16980353181) (lf 16980353181))) (node (node (lf 9887652997285959254020) (lf 3473729) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 59926403915789) (lf 139648580960286) (lf 59926403915789) (lf 59926403915789)) (node (lf 126457260597382) (lf 1130534358286712852) (lf 126457260597382) (lf 126457260597382)) (node (lf 16443547813) (lf 8781587017975575740452) (lf 16443547813) (lf 16443547813))) (node (node (lf 86321931657363) (lf 3219847) (lf 86321931657363) (lf 86321931657363)) (node (lf 64325255864357) (lf 9298113870836938735660) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707854109071898132620) (lf 1130531062973005892) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135037413930401964) (lf 9445840980998586548332) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 3825410069) (lf 9371765728147973521432) (lf 3825410069) (lf 3825410069)) (node (lf 31339772813337) (lf 138550545711156) (lf 31339772813337) (lf 31339772813337)) (node (lf 65426780905495) (lf 8560027917512914272268) (lf 65426780905495) (lf 65426780905495)) (lf 1024123))) (node (node (node (lf 4630683653) (lf 3473693) (lf 4630683653) (lf 4630683653)) (node (lf 56628540203047) (lf 9371900838335818137628) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953575583) (lf 138552693194836) (lf 12953575583) (lf 12953575583)) (node (lf 14967038111) (lf 1153022668266995744) (lf 14967038111) (lf 14967038111))) (node (node (lf 95118293049477) (lf 3391821) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739076749) (lf 109962437656616) (lf 130303739076749) (lf 130303739076749)) (node (lf 7047094345) (lf 107762541953056) (lf 7047094345) (lf 7047094345)) (node (lf 15638257831) (lf 9445561719338782097446) (lf 15638257831) (lf 15638257831))) (node (node (lf 6641530511650192507012) (lf 6198808653873847435288) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101716973625493) (lf 7896026214343152943150) (lf 101716973625493) (lf 101716973625493)) (node (lf 1712209) (lf 1130531063778312272) (lf 1712209) (lf 1712209)) (lf 1990771)) (node (node (lf 1302683) (lf 117657945423896) (lf 1302683) (lf 1302683)) (node (lf 106115288703129) (lf 7896161326730020814902) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510272537) (lf 1071934784021987342) (lf 6510272537) (lf 6510272537)) (lf 9445872513900345131228))) (node (node (node (lf 2617434119) (lf 3260711) (lf 2617434119) (lf 2617434119)) (node (lf 57727112241189) (lf 92369580261406) (lf 57727112241189) (lf 57727112241189)) (node (lf 11806492703664705568800) (lf 139654889193596) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 140752589668560) (lf 1107999865461932064) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 96217938911367) (lf 3473755) (lf 96217938911367) (lf 96217938911367)) (node (lf 16040452263) (lf 138549740404776) (lf 16040452263) (lf 16040452263)) (node (lf 13758980235) (lf 936838892849070116) (lf 13758980235) (lf 13758980235)) (node (lf 128108541542600) (lf 8707908139066776682552) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 84023517546408279848181766) (lf 6346436649659320827928) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 31339772698647) (lf 9298077843139431333934) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309215443) (lf 1130537662727225452) (lf 16309215443) (lf 16309215443)) (lf 13724936101521842143284)) (node (node (lf 990895282651873420) (lf 6346436651858344083484) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564861) (lf 112163071557696) (lf 1564861) (lf 1564861)) (node (lf 2056413) (lf 9076861011850404134926) (lf 2056413) (lf 2056413)) (lf 9445881521099733975230))) (node (node (node (lf 1188989886728962052) (lf 3359031) (lf 1188989886728962052) (lf 1188989886728962052)) (node (lf 128105521160357) (lf 105563719991326) (lf 128105521160357) (lf 128105521160357)) (node (lf 125907571875973) (lf 1130494775464869902) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047258181) (lf 7674593222366639472676) (lf 7047258181) (lf 7047258181))) (node (node (lf 12013723795) (lf 3309929) (lf 12013723795) (lf 12013723795)) (node (lf 3691421747) (lf 100067101294636) (lf 3691421747) (lf 3691421747)) (node (lf 100344827939109294114947084) (lf 1130534359494672422) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792478765) (lf 8707908146763358076998) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7895918115861830975622) (lf 6715398552731947221016) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135802102669479) (lf 7822284277342989189172) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510330671253) (lf 8707502790911056789516) (lf 121510330671253) (lf 121510330671253)) (lf 69826975031351)) (node (node (lf 18144022470681) (lf 6641611578635998052380) (lf 18144022470681) (lf 18144022470681)) (node (lf 4362575917) (lf 112163608428616) (lf 4362575917) (lf 4362575917)) (node (lf 6510321693) (lf 891795194289324054) (lf 6510321693) (lf 6510321693)) (lf 141304291655872)))) (node (node (node (node (lf 1204359) (lf 3162383) (lf 1204359) (lf 1204359)) (node (lf 99517145063557) (lf 105563585773596) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362592311) (lf 1671244) (lf 4362592311) (lf 4362592311)) (node (lf 8523620447) (lf 891803990382395424) (lf 8523620447) (lf 8523620447))) (node (node (lf 10537246859) (lf 3178821) (lf 10537246859) (lf 10537246859)) (node (lf 90673421238057828838834188) (lf 94569274638376) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57729259987013) (lf 1130494776001740822) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986815079) (lf 8707908128071660404772) (lf 7986815079) (lf 7986815079))) (node (node (lf 117108525670547) (lf 3441021) (lf 117108525670547) (lf 117108525670547)) (node (lf 93091568025198314593337380) (lf 9371909854331165917228) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7449747527) (lf 1130537660042870852) (lf 7449747527) (lf 7449747527)) (lf 8523735147)) (node (node (lf 101715094462613) (lf 105563317338136) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737953542185) (lf 7527136373262611120182) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804653068487) (lf 7674737324360576057356) (lf 135804653068487) (lf 135804653068487)) (lf 2056435))) (node (node (node (lf 13221601413) (lf 3408159) (lf 13221601413) (lf 13221601413)) (node (lf 10847144912193109417990) (lf 123155772080156) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 17114325175) (lf 138552827412566) (lf 17114325175) (lf 17114325175)) (node (lf 53332689952801) (lf 1062957271447273504) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 7527046286980775231620) (lf 3408207) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 61026049810447) (lf 112161460944936) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912455614661) (lf 138002668584992) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781959) (lf 8707908129171172032550) (lf 16577781959) (lf 16577781959))) (node (node (lf 7822230220957683957892) (lf 7526974227183351070744) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 134702859460773) (lf 9371765740242601426990) (lf 134702859460773) (lf 134702859460773)) (node (lf 123709085556937) (lf 1130537660848177232) (lf 123709085556937) (lf 123709085556937)) (lf 7986896979)) (node (node (lf 18143888187405) (lf 123155503644696) (lf 18143888187405) (lf 18143888187405)) (node (lf 864792845495992488) (lf 117659958689846) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6510157849) (lf 7674584203072756809742) (lf 6510157849) (lf 6510157849)) (lf 9335178535360133824700))) (node (node (node (lf 11208351879) (lf 3391789) (lf 11208351879) (lf 11208351879)) (node (lf 3825541157) (lf 7527055295275178770462) (lf 3825541157) (lf 3825541157)) (node (lf 17248559289) (lf 1130494775330652172) (lf 17248559289) (lf 17248559289)) (node (lf 942183) (lf 1108013059601661984) (lf 942183) (lf 942183))) (node (node (lf 1712271) (lf 3375457) (lf 1712271) (lf 1712271)) (node (lf 131403384971431) (lf 95669054717996) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535388921925) (lf 1062939682415673380) (lf 44535388921925) (lf 44535388921925)) (node (lf 128108541313192) (lf 8560181070686570725444) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 87421443301511) (lf 92369177608216) (lf 87421443301511) (lf 87421443301511)) (node (lf 65424633258007) (lf 9371900848231422787630) (lf 65424633258007) (lf 65424633258007)) (node (lf 5704933445) (lf 1130538762238869612) (lf 5704933445) (lf 5704933445)) (lf 139104664461525)) (node (node (lf 34636831121423) (lf 7895963154052764991516) (lf 34636831121423) (lf 34636831121423)) (node (lf 2056381) (lf 116561118134336) (lf 2056381) (lf 2056381)) (node (lf 2056415) (lf 828743699054985236) (lf 2056415) (lf 2056415)) (lf 70927023841377))) (node (node (node (lf 9597722763) (lf 3211577) (lf 9597722763) (lf 9597722763)) (node (lf 3154485291) (lf 9298059819944828796958) (lf 3154485291) (lf 3154485291)) (node (lf 1026937276964864197) (lf 1062934733740933134) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 7315693605) (lf 9002758795676143108132) (lf 7315693605) (lf 7315693605))) (node (node (lf 15944596496403) (lf 3482023) (lf 15944596496403) (lf 15944596496403)) (node (lf 12148170899) (lf 7896071249239915102252) (lf 12148170899) (lf 12148170899)) (node (lf 130306155323595) (lf 1130511270958104632) (lf 130306155323595) (lf 130306155323595)) (node (lf 13429788191944845590572) (lf 9076870049835984470086) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7896026205551422750854) (lf 95667712540696) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015642742935) (lf 9298023803242437673012) (lf 105015642742935) (lf 105015642742935)) (node (lf 990909030104334484) (lf 738667307118886924) (lf 990909030104334484) (lf 990909030104334484)) (lf 140204310421687)) (node (node (lf 53328528793625) (lf 7895990175650529263644) (lf 53328528793625) (lf 53328528793625)) (node (lf 4094074909) (lf 117661166649416) (lf 4094074909) (lf 4094074909)) (node (lf 8389369933) (lf 7674584207470803320854) (lf 8389369933) (lf 8389369933)) (lf 3195139)))) (node (node (node (node (lf 106501) (lf 3195157) (lf 106501) (lf 106501)) (node (lf 810742502202318980) (lf 109961632350236) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 4228309039) (lf 139651667968076) (lf 4228309039) (lf 4228309039)) (node (lf 6376054815) (lf 1107976775717404704) (lf 6376054815) (lf 6376054815))) (node (node (lf 112710479093899) (lf 3293509) (lf 112710479093899) (lf 112710479093899)) (node (lf 95119232770189) (lf 7379508369780556333096) (lf 95119232770189) (lf 95119232770189)) (node (lf 7047028807) (lf 1062934734277804054) (lf 7047028807) (lf 7047028807)) (node (lf 7449927751) (lf 9003074047650059616292) (lf 7449927751) (lf 7449927751))) (node (node (lf 117108525703317) (lf 3359103) (lf 117108525703317) (lf 117108525703317)) (node (lf 101716973740181) (lf 138550008840236) (lf 101716973740181) (lf 101716973740181)) (node (lf 5033746447) (lf 1044943975603830854) (lf 5033746447) (lf 5033746447)) (lf 140203773485231)) (node (node (lf 101165338640532) (lf 7896125281440327368728) (lf 101165338640532) (lf 101165338640532)) (node (lf 11511025036863824265240) (lf 9371810780636921724982) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 999917328870719638) (lf 9003074034455920082956) (lf 999917328870719638) (lf 999917328870719638)) (lf 114852675792889672658288700))) (node (node (node (lf 882795696851353733) (lf 3522847) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 819750800968704134) (lf 138548935098396) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 9371810785588483047582) (lf 9372081014206750490710) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 8657838113) (lf 936857579513495584) (lf 8657838113) (lf 8657838113))) (node (node (lf 3154370575) (lf 3293523) (lf 3154370575) (lf 3154370575)) (node (lf 11142112669538808283150) (lf 116559507521576) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 114362699792580) (lf 138004682096672) (lf 114362699792580) (lf 114362699792580)) (node (lf 1908841) (lf 9076861025044543668262) (lf 1908841) (lf 1908841))) (node (node (lf 47830836387863) (lf 9371648634557661675544) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002857885867424759972) (lf 105564793733166) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123159329734856) (lf 1130534363923857512) (lf 123159329734856) (lf 123159329734856)) (lf 16577880275)) (node (node (lf 85837127663781805736280084) (lf 138548666662936) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 864792845361676440) (lf 138550679928886) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 778333) (lf 9445561706144642564110) (lf 778333) (lf 778333)) (lf 115457138711704186634616894))) (node (node (node (lf 13356032135) (lf 3408175) (lf 13356032135) (lf 13356032135)) (node (lf 11342766245) (lf 9371729702649489375262) (lf 11342766245) (lf 11342766245)) (node (lf 55531042086981) (lf 1130531059214909452) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990885) (lf 1153051255569743904) (lf 1990885) (lf 1990885))) (node (node (lf 1543675923) (lf 3539297) (lf 1543675923) (lf 1543675923)) (node (lf 1433773) (lf 7084360466799689891884) (lf 1433773) (lf 1433773)) (node (lf 59928820162629) (lf 1130512369261789222) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960235) (lf 8560226106682844512324) (lf 16040960235) (lf 16040960235))) (node (node (lf 118207768879239) (lf 6715389545532692463640) (lf 118207768879239) (lf 118207768879239)) (node (lf 93696104730989123407855638) (lf 1425454) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5704818709) (lf 1108016360619688046) (lf 5704818709) (lf 5704818709)) (lf 1135041812513980628)) (node (node (lf 86441664369572064459407374) (lf 6641602571436743295004) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1466539) (lf 9371909865326282195008) (lf 1466539) (lf 1466539)) (node (lf 1728667) (lf 1107966880112705556) (lf 1728667) (lf 1728667)) (lf 141304359002337))) (node (node (node (lf 13624270987) (lf 3391803) (lf 13624270987) (lf 13624270987)) (node (lf 11745452171) (lf 116558836432926) (lf 11745452171) (lf 11745452171)) (node (lf 1026937276964839556) (lf 85222083526676) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15906709733) (lf 8560118002699601379364) (lf 15906709733) (lf 15906709733))) (node (node (lf 46731190542357) (lf 3309941) (lf 46731190542357) (lf 46731190542357)) (node (lf 1089971177462849682) (lf 9371810775139363586092) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 121510062301381) (lf 1062950677531951160) (lf 121510062301381) (lf 121510062301381)) (node (lf 130307900154029) (lf 9076870055333542608976) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1677910037) (lf 7084360455804573614104) (lf 1677910037) (lf 1677910037)) (node (lf 9076653869361651925158) (lf 7896125296833490157620) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269653250196) (lf 891789696731185164) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 140204310192311)) (node (node (lf 53330676293661) (lf 9371729701549977747484) (lf 53330676293661) (lf 53330676293661)) (node (lf 8389107741) (lf 138551887888456) (lf 8389107741) (lf 8389107741)) (node (lf 15101305037) (lf 9076861016248450646038) (lf 15101305037) (lf 15101305037)) (lf 3350935))))) (node (node (node (node (node (lf 155655) (lf 3211529) (lf 155655) (lf 155655)) (node (lf 1351717) (lf 7084369465202851627036) (lf 1351717) (lf 1351717)) (node (lf 12685058205) (lf 116561923440716) (lf 12685058205) (lf 12685058205)) (node (lf 14832803997) (lf 1044925280483049504) (lf 14832803997) (lf 14832803997))) (node (node (lf 42333143932939) (lf 3375425) (lf 42333143932939) (lf 42333143932939)) (node (lf 24741897609229) (lf 123155906297886) (lf 24741897609229) (lf 24741897609229)) (node (lf 118210990497927) (lf 1130517865612050452) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906676933) (lf 7674737337554715590692) (lf 15906676933) (lf 15906676933))) (node (node (lf 83418980840616371656237074) (lf 3342711) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 64324987412517) (lf 7896161321232462676012) (lf 64324987412517) (lf 64324987412517)) (node (lf 8707854109071898132676) (lf 1130538758749208632) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135037413930598604) (lf 9076870070726705397868) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 2214797333) (lf 100065759117336) (lf 2214797333) (lf 2214797333)) (node (lf 1515577) (lf 9371900851529957670964) (lf 1515577) (lf 1515577)) (node (lf 7986667543) (lf 1107962482066194444) (lf 7986667543) (lf 7986667543)) (lf 1112522164304265398))) (node (node (node (lf 2483134469) (lf 3375389) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 116558702215196) (lf 1368103) (lf 1368103)) (node (lf 8523341855) (lf 1736788) (lf 8523341855) (lf 8523341855)) (node (lf 17114603743) (lf 1044936275599491104) (lf 17114603743) (lf 17114603743))) (node (node (lf 11611119757) (lf 3293511) (lf 11611119757) (lf 11611119757)) (node (lf 12684992653) (lf 105564391079976) (lf 12684992653) (lf 12684992653)) (node (lf 7047028805) (lf 90168208162848) (lf 7047028805) (lf 7047028805)) (node (lf 16040927463) (lf 8707691956389057855526) (lf 16040927463) (lf 16040927463))) (node (node (lf 117108525670533) (lf 3506559) (lf 117108525670533) (lf 117108525670533)) (node (lf 103916265447589) (lf 9297969756748374245422) (lf 103916265447589) (lf 103916265447589)) (node (lf 12322920488879407054862) (lf 1130537660177088582) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 139654017663150)) (node (node (lf 253979) (lf 9298113859841822457880) (lf 253979) (lf 253979)) (node (lf 101717107974297) (lf 7896125297933001785398) (lf 101717107974297) (lf 101717107974297)) (node (lf 5839167561) (lf 747675606019473422) (lf 5839167561) (lf 5839167561)) (lf 141304224653533))) (node (node (node (lf 581639) (lf 3309861) (lf 581639) (lf 581639)) (node (lf 1384489) (lf 7084306415907579953182) (lf 1384489) (lf 1384489)) (node (lf 11806492703664705601592) (lf 2064508) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 123709958095056) (lf 1044949469739221024) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 11745222791) (lf 3342681) (lf 11745222791) (lf 11745222791)) (node (lf 16040452267) (lf 1376296) (lf 16040452267) (lf 16040452267)) (node (lf 630859) (lf 140747891277856) (lf 630859) (lf 630859)) (node (lf 1621353597059530792) (lf 8781541992974418231352) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 84022336846697872777953286) (lf 7084261376612771282968) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1499191) (lf 109962840309806) (lf 1499191) (lf 1499191)) (node (lf 14430150867) (lf 1071986464089030764) (lf 14430150867) (lf 14430150867)) (lf 68727329169461)) (node (node (lf 846763051944411276) (lf 86871887822876) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 516139) (lf 109964048269376) (lf 516139) (lf 516139)) (node (lf 1827037) (lf 9003056021156922195982) (lf 1827037) (lf 1827037)) (lf 141304358887615))) (node (node (node (lf 1188989886728814596) (lf 3375413) (lf 1188989886728814596) (lf 1188989886728814596)) (node (lf 128105521160359) (lf 100066161770526) (lf 128105521160359) (lf 128105521160359)) (node (lf 125907840344261) (lf 1153059502712422412) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 1153056753127964704) (lf 1876069) (lf 1876069))) (node (node (lf 10134659219) (lf 3178857) (lf 10134659219) (lf 10134659219)) (node (lf 1581225) (lf 7822239236948668891180) (lf 1581225) (lf 1581225)) (node (lf 100344827939109294114947140) (lf 1062940781927301158) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15772246187) (lf 9003074065242245660740) (lf 15772246187) (lf 15772246187))) (node (node (lf 118208171532423) (lf 9297933715856727310360) (lf 118208171532423) (lf 118208171532423)) (node (lf 105015777091735) (lf 7822239241346715402292) (lf 105015777091735) (lf 105015777091735)) (node (lf 117112149942421) (lf 1153056753127964699) (lf 117112149942421) (lf 117112149942421)) (lf 1135041811574325428)) (node (node (lf 999903581552459926) (lf 94568469331996) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 9224227824150015983770) (lf 138551351017536) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321749) (lf 9076861015148939018260) (lf 6510321749) (lf 6510321749)) (lf 141304291885248)))) (node (node (node (node (lf 1138821) (lf 3326217) (lf 1138821) (lf 1138821)) (node (lf 10773348927599102173188) (lf 9371765730346996776988) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 16980091037) (lf 117661435084876) (lf 16980091037) (lf 16980091037)) (node (lf 1826911) (lf 1153011673150554144) (lf 1826911) (lf 1826911))) (node (node (lf 9887797112474035109892) (lf 3506497) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11068316684945203691532) (lf 138549069316126) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1035945575462789254) (lf 1130538756333289492) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15369543845) (lf 9002947946860493013028) (lf 15369543845) (lf 15369543845))) (node (node (lf 99516071190675) (lf 3375485) (lf 99516071190675) (lf 99516071190675)) (node (lf 64325255864341) (lf 9371900847131911159852) (lf 64325255864341) (lf 64325255864341)) (node (lf 8707854107422429315212) (lf 1062957274601717828) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298226494919463764140) (lf 9076897093423981297774) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3825475609) (lf 7822284261949826400280) (lf 3825475609) (lf 3825475609)) (node (lf 35737953558569) (lf 138550545711156) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804116164807) (lf 8707691942095406694412) (lf 135804116164807) (lf 135804116164807)) (lf 1040507))) (node (node (node (lf 4630814725) (lf 3490077) (lf 4630814725) (lf 4630814725)) (node (lf 10846928735012546469894) (lf 117658213859356) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 17114341567) (lf 139652204838996) (lf 17114341567) (lf 17114341567)) (node (lf 17114587295) (lf 891820483057057824) (lf 17114587295) (lf 17114587295))) (node (node (lf 112710479093893) (lf 3457357) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707709974640019669132) (lf 109962437656616) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 663625) (lf 138001863180320) (lf 663625) (lf 663625)) (node (lf 16577847527) (lf 8560172046994641551398) (lf 16577847527) (lf 16577847527))) (node (node (lf 7822122132367603810436) (lf 6346382606463792283672) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134702591025317) (lf 100067235512366) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436448841) (lf 1062963871671484496) (lf 5436448841) (lf 5436448841)) (lf 7986913395)) (node (node (lf 1269907) (lf 9298122867041077215256) (lf 1269907) (lf 1269907)) (node (lf 101716973658265) (lf 116560447045686) (lf 101716973658265) (lf 101716973658265)) (node (lf 6510256201) (lf 1107963581577822222) (lf 6510256201) (lf 6510256201)) (lf 9445872513900345131196))) (node (node (node (lf 4764917767) (lf 3309863) (lf 4764917767) (lf 4764917767)) (node (lf 3825541159) (lf 6420241643651337650206) (lf 3825541159) (lf 3825541159)) (node (lf 11806492703664571351072) (lf 129752774959212) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 140752589652176) (lf 1153035862406725664) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 783713206178758790) (lf 3490139) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12819226767) (lf 6641611587432091074604) (lf 12819226767) (lf 12819226767)) (node (lf 15772246155) (lf 1130517866685792292) (lf 15772246155) (lf 15772246155)) (node (lf 128108541542568) (lf 9076861034940148318264) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 87421443301523) (lf 6420223625954293252120) (lf 87421443301523) (lf 87421443301523)) (node (lf 65424767508519) (lf 7896161322331974303790) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430134419) (lf 1108015258624950299) (lf 14430134419) (lf 14430134419)) (lf 139104664576213)) (node (node (lf 8117414155484147122316) (lf 6420223628153316507676) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548467) (lf 112163071557696) (lf 1548467) (lf 1548467)) (node (lf 1810587) (lf 9076870019049658892302) (lf 1810587) (lf 1810587)) (lf 9445881521099197104318))) (node (node (node (lf 1138699) (lf 3408183) (lf 1138699) (lf 1138699)) (node (lf 15637881001) (lf 7527172388865490616350) (lf 15637881001) (lf 15637881001)) (node (lf 125908377247941) (lf 1130504671069667342) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258149) (lf 8560036937906308562980) (lf 7047258149) (lf 7047258149))) (node (node (lf 14161207443) (lf 3342697) (lf 14161207443) (lf 14161207443)) (node (lf 3691405331) (lf 9297978762848117375020) (lf 3691405331) (lf 3691405331)) (node (lf 100344827939107644646129676) (lf 1130537658029604902) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68726792429645) (lf 8781695123058330501190) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 7896026205551489900690) (lf 7527055291976643887128) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 135802102669463) (lf 7896071253637961613364) (lf 135802102669463) (lf 135802102669463)) (node (lf 134705007206549) (lf 9445372553860781031436) (lf 134705007206549) (lf 134705007206549)) (lf 13798732086116386390070)) (node (node (lf 35736342749213) (lf 6715398554930970476572) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362575901) (lf 112163608428616) (lf 4362575901) (lf 4362575901)) (node (lf 6241820749) (lf 1071939182068498454) (lf 6241820749) (lf 6241820749)) (lf 141304157438144)))) (node (node (node (node (lf 1204363) (lf 3424531) (lf 1204363) (lf 1204363)) (node (lf 125906229469349) (lf 9298023790048298139676) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362592303) (lf 138552156323916) (lf 4362592303) (lf 4362592303)) (node (lf 6510338079) (lf 936839987327189024) (lf 6510338079) (lf 6510338079))) (node (node (lf 11610988683) (lf 3195205) (lf 11610988683) (lf 11610988683)) (node (lf 11611234469) (lf 94569274638376) (lf 11611234469) (lf 11611234469)) (node (lf 4899528773) (lf 1130504671606538262) (lf 4899528773) (lf 4899528773)) (node (lf 7047274567) (lf 8781695104366632828964) (lf 7047274567) (lf 7047274567))) (node (node (lf 117110136283283) (lf 3473789) (lf 117110136283283) (lf 117110136283283)) (node (lf 93091568025198314593337364) (lf 1409068) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5436399631) (lf 1130538759554515012) (lf 5436399631) (lf 5436399631)) (lf 7449960495)) (node (node (lf 101165338640532) (lf 7822320290746845429784) (lf 101165338640532) (lf 101165338640532)) (node (lf 35737953542169) (lf 7822284278442500816950) (lf 35737953542169) (lf 35737953542169)) (node (lf 122609976533143) (lf 8707908114877520871436) (lf 122609976533143) (lf 122609976533143)) (lf 2056427))) (node (node (node (lf 11074183301) (lf 3440927) (lf 11074183301) (lf 11074183301)) (node (lf 100617059377319) (lf 1277980) (lf 100617059377319) (lf 100617059377319)) (node (lf 12819226783) (lf 139652339056726) (lf 12819226783) (lf 12819226783)) (node (lf 6510321745) (lf 1071964470836232224) (lf 6510321745) (lf 6510321745))) (node (node (lf 1171471) (lf 3457359) (lf 1171471) (lf 1171471)) (node (lf 34637770711055) (lf 112161460944936) (lf 34637770711055) (lf 34637770711055)) (node (lf 128106595147973) (lf 127553751547936) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781927) (lf 9003056034351061729318) (lf 16577781927) (lf 16577781927))) (node (node (lf 7822230220957885309060) (lf 85772107743256) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 134702859460757) (lf 7527136368864564609070) (lf 134702859460757) (lf 134702859460757)) (node (lf 14027432137) (lf 1130538760359821392) (lf 14027432137) (lf 14027432137)) (lf 16577896691)) (node (node (lf 51129505521677) (lf 1245208) (lf 51129505521677) (lf 51129505521677)) (node (lf 864792845495992472) (lf 117659958689846) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1549285556453179416) (lf 8560027918612425900046) (lf 1549285556453179416) (lf 1549285556453179416)) (lf 2089087))) (node (node (node (lf 13355835527) (lf 3457325) (lf 13355835527) (lf 13355835527)) (node (lf 57728185999397) (lf 95668115193886) (lf 57728185999397) (lf 57728185999397)) (node (lf 1153027620231151800) (lf 1130504670935449612) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1594336947366314084) (lf 1153049056546455584) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 1712269) (lf 3408225) (lf 1712269) (lf 1712269)) (node (lf 131403384971407) (lf 95669054717996) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535388921869) (lf 1153059504323035172) (lf 44535388921869) (lf 44535388921869)) (node (lf 128108407095464) (lf 8707755023276515573828) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 100615985504407) (lf 92369177608216) (lf 100615985504407) (lf 100615985504407)) (node (lf 65424633159703) (lf 117659421818926) (lf 65424633159703) (lf 65424633159703)) (node (lf 46734814781461) (lf 1153059509154873452) (lf 46734814781461) (lf 46734814781461)) (lf 139104664461493)) (node (node (lf 86440483642843358226989070) (lf 92369446043676) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1564851) (lf 9371900858127027437632) (lf 1564851) (lf 1564851)) (node (lf 1826971) (lf 891794094777696276) (lf 1826971) (lf 1826971)) (lf 70927023841345))) (node (node (node (lf 11476770955) (lf 3277113) (lf 11476770955) (lf 11476770955)) (node (lf 11745468587) (lf 112160789856286) (lf 11745468587) (lf 11745468587)) (node (lf 954875284611965060) (lf 1130537656418992142) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7852564549) (lf 9445480653445977653284) (lf 7852564549) (lf 7852564549))) (node (node (lf 46731190509587) (lf 3178869) (lf 46731190509587) (lf 46731190509587)) (node (lf 16308936883) (lf 105564659515436) (lf 16308936883) (lf 16308936883)) (node (lf 130305886871749) (lf 1130512370469748792) (lf 130305886871749) (lf 130305886871749)) (node (lf 13429720636300764741676) (lf 9445804931310846591046) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1253401) (lf 95667712540696) (lf 1253401) (lf 1253401)) (node (lf 135802505322663) (lf 109963242962996) (lf 135802505322663) (lf 135802505322663)) (node (lf 1098999269653364884) (lf 747674506507845644) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 135805995245751)) (node (node (lf 53330676293663) (lf 95667980976156) (lf 53330676293663) (lf 53330676293663)) (node (lf 8389107765) (lf 117661166649416) (lf 8389107765) (lf 8389107765)) (node (lf 6241755165) (lf 7305658333195195957270) (lf 6241755165) (lf 6241755165)) (lf 3219847)))) (node (node (node (node (lf 172037) (lf 3277077) (lf 172037) (lf 172037)) (node (lf 1026919682631073957) (lf 7896125283639350624284) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 4228309023) (lf 117661971955796) (lf 4228309023) (lf 4228309023)) (node (lf 1040479) (lf 1153012772662198304) (lf 1040479) (lf 1040479))) (node (node (lf 112711552835723) (lf 3342661) (lf 112711552835723) (lf 112711552835723)) (node (lf 130303739125901) (lf 98967321215016) (lf 130303739125901) (lf 130303739125901)) (node (lf 598087) (lf 1130533258909286422) (lf 598087) (lf 598087)) (node (lf 7449927719) (lf 9076861023945032040484) (lf 7449927719) (lf 7449927719))) (node (node (lf 99516071190661) (lf 3383707) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702591025331) (lf 139649520484396) (lf 134702591025331) (lf 134702591025331)) (node (lf 7449698319) (lf 1130531063107223622) (lf 7449698319) (lf 7449698319)) (lf 140203773452463)) (node (node (lf 12349284502) (lf 112160387203096) (lf 12349284502) (lf 12349284502)) (node (lf 11511056563710617518104) (lf 7896107283534492270646) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1108007568553951382) (lf 9076861010750892507148) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 114852675792889672121417788))) (node (node (node (lf 1105927) (lf 3244321) (lf 1105927) (lf 1105927)) (node (lf 1035927981531660455) (lf 139648446742556) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1581121) (lf 1835104) (lf 1581121) (lf 1581121)) (node (lf 70925010214945) (lf 1044943972181000224) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 9961448981879698046982) (lf 3375445) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11142328850567594852390) (lf 117659019165736) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1044949476249747652) (lf 135247849324571) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1621353597059760200) (lf 9076870032243798425638) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 47832447000599) (lf 6198817661073102192664) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857885867424759956) (lf 105564793733166) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728595) (lf 1130537662458789992) (lf 1728595) (lf 1728595)) (lf 16577880243)) (node (node (lf 85837127663781805736280076) (lf 139648178307096) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516157) (lf 139650191573046) (lf 516157) (lf 516157)) (node (lf 761931) (lf 7305793436785970806798) (lf 761931) (lf 761931)) (lf 115457138711704186097745982))) (node (node (node (lf 891803995751956615) (lf 3440943) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 101716168335525) (lf 7084360459103108497438) (lf 101716168335525) (lf 101716168335525)) (node (lf 11953868503918762827780) (lf 1062934733606715404) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1925351) (lf 1108016358136594464) (lf 1925351) (lf 1925351))) (node (node (lf 3422724115) (lf 3162467) (lf 3422724115) (lf 3422724115)) (node (lf 1433769) (lf 7896017206044386557996) (lf 1433769) (lf 1433769)) (node (lf 44535388872717) (lf 1130517866820010022) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726091) (lf 8707908145663846449220) (lf 15906726091) (lf 15906726091))) (node (node (lf 118209782161559) (lf 7822194189957278826520) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107957927) (lf 138550143057966) (lf 101717107957927) (lf 101717107957927)) (node (lf 7852433429) (lf 1130538762373087342) (lf 7852433429) (lf 7852433429)) (lf 1135041812513980596)) (node (node (lf 105014031999119) (lf 6715389547731715719196) (lf 105014031999119) (lf 105014031999119)) (node (lf 2056371) (lf 123158187999296) (lf 2056371) (lf 2056371)) (node (lf 2056395) (lf 1153002877057499156) (lf 2056395) (lf 2056395)) (lf 141304359002305))) (node (node (node (lf 13624500363) (lf 3440955) (lf 13624500363) (lf 13624500363)) (node (lf 15772016811) (lf 116558836432926) (lf 15772016811) (lf 15772016811)) (node (lf 1630279) (lf 1130494775867523092) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 8707691955289546227748) (lf 16443580645) (lf 16443580645))) (node (node (lf 46732801155093) (lf 3211639) (lf 46732801155093) (lf 46732801155093)) (node (lf 1482805) (lf 7527172396562072010796) (lf 1482805) (lf 1482805)) (node (lf 130306155323589) (lf 1130533261190987832) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127590605) (lf 9445804936808404729936) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 2214797335) (lf 7379508360984463310872) (lf 2214797335) (lf 2214797335)) (node (lf 9076653869361651925142) (lf 112162266251316) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761367) (lf 936825693675978764) (lf 1761367) (lf 1761367)) (lf 135805189939383)) (node (node (lf 53330676293657) (lf 7896017197248293535772) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953559221) (lf 139651399532616) (lf 12953559221) (lf 12953559221)) (node (lf 16980386013) (lf 747687700647411744) (lf 16980386013) (lf 16980386013)) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p33812 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5b6006816ca12b093c118902f00d1424e02a8240a1231a640268232a11f03740bd834d0466052c426908d91e6208a1a2c05709190d061a283cf0681422e2fd90898c4a191a7c4c05d1f11421e0ac862d0b3d421608e86070aed420e25d86810d992dd65728b7507f62b72572c3f107d60fb457250818b9a171c21a87cc82e7064c0c58dd482df05cc00a816ea0ff41fc70382551c4d41fe12c825b1c0141f6019821ca0f726041cd8b72a0f3039c09647678e8e28a23b0c5fb0c8d1c463b3865d0ec11c36388865b0e1941de48b885791ea215a83ac6470c4e1f9c32650738d2e1b12838c275058141be3478224a0db159c2f1506b87a60f3431481e8a0d306d451b5067886610dc122506588620dea831c0e702d93cbe160878f1e5d418644288eea0bf009c146820ca0bb039c099505b82520cfa82cc7930f221fa2828c3e70e7e0bf23c4c7370ec51e163c286610f11407617683cb203a243a7abc1ad1eae178a08ac11520a1415e35b82448c9f17ec2fe847c8c9b193c2e3864ca0ab24a4441c3cb1126220a829c35d124621c64848870a0a3181c226504f89a2178a0e6c1ab039941363148646a09715243a05049914623e648688f8a08f0c7409650458f861c82821c2790031410603c84d0a07f0d3c119503d85621c9281dc051090540e642288fb91e623ea81bc2f307cd40d601c812ea0671acc3325031846640be3948804a05b0834815c06710832104814c90d100d409e39488e6a04b019c811c8a112162012810c6650f2a1cf42f1501f8d4e1b3a80ec91f10f5406e20b8446a033242c45050178b9e17842844aa1869e2a8263dc18702fe31ea80ac6a70d9940463ca9010a02719b4251846084ef1c9413b83e6a0231ce42f1500f861619bc015820ea01b19b425386c4a0170e74425890b10e540263ac87b0a00f039c0975005887610dc3935003898e17a427450018c5e10ec3e74f3988663ce27ffc60308ca14227fec7930c561df43e64ffb834e107c09d81d89ff3069c21180bd03b53f3620b8fcc9fef1d543a786649feb0fec378879e9fe719042258ff191b2236c44741e7835a079a3d9c793085e189c3f087cd0d5e100c2ff87b30b7f1b7409b44f18c4e3fc2275c4eb0b7e13c27f8c7930fc2310e21787ce9883173c2e381e897bf2f7c62187d718813fbe0d2855f03793fb630487b2826f1e443d887b30e6e1a1433241318262004409b4feb807211da3fbc8070feb002c3fb87f49fd31b8c2684fe380b63f8a7f3c6410f7e3f9648e88d49fc7166435a84909fc310e43e84fdf86d6099c1214fdd8cde08327edc26306d6090a2b5c4351eed15962b2856b0bc53f66356826504813f5e34986c69fab1dc432986c49fa719fc3674fd18c0614327e7c2f306f93f361f8844a9f9700e42b881329f933ed443a4fc79216239a7e2c0e702e11f463c987d090ef23cc43b4fc3807600627e0c5470bc53efe191833507cd3ef625b8fae9f771a1c281847c91873eec3624007800e0004461481d921a20727ddcfb511d13ee6347803b08f13ede469889c9187042446185b69f6b24344204fb38e6e1e1a7d8c4b91f5f1aac24649978aba265a424c0e907cd1ff63fe8848810306c40404f8385920b0c1f348c591e62312419cf8310653eb600b81749f3b3e744194fab8a4a3cd63ff8838916f3cd445b4fa98f26091435986b70fa13e9e35c848c9f4b1adc1214fa381ce05aa7d0c5350c8d3e7e20581ca9f3b247c46a4127824e045400c4f9b8222048400c41cb8c0e072a7ccc6030ae93e5e35c84909eff06ac7bf4f958d7209127c9c5470af5204e48088129efb06ac7be48b3923e22ca40fc8f3103d23c648088f09f231cdc3ae48c3918620727c7c5ff08123e363c887b29f17243444b4f898d72090a7c3c82911ad1ffe3ff88b690ab244c42a4f859222235a7c1c91f121d3e063ef8c469ee706ac7b94f7f8c163df620081cc9ef72274469884691872434461482f8c1620ba7bcc86b121220aa7b9c60d1ee53dde3c987ca9eeb225c48688e89ee7103c0e64f718dba1c2248ac86b121224527b7c6a90d991b5e32c87828dab1b5432c86d69edb198433187209ed7196432d87209ed3200448c4f67825611c42be4f65870a3d8e1ee82da9ec3212c48588949ebf1e4420687050f693cf63c68f3c9e8310547a04f5d9e8e11227adc8891053244c4144f599e8e111a7abc0ef03cd3d564448869922621a27a9c0b104320aba7a8c0f31e9f1d0c2bb4f4d85e63d2e13b840507cd3d260d285f903793d1e48888889e8b101c08d844c9e8707340e4840702653d06176835c9e7f0eac0cf4f3d8bf21e7279dc12303413ce60d6815703cd3cde33f86cc91bf1a2c23d47299216212a393c7270cbe1ca2448c929088e200e40188908fe71fcc46f86569e5f3cbc3df4f3591ea2492799c3ab02b6067a798c2c11e5f2494430c8f510c13cb621c842b0fcd216e48f885a9e57039c00c4f29835a07a2793c5470aed244648989109e4b069c20c844b03b63c8e4438f21923e20ca78fc9271077236c41d491d923e247278ec44b1e37247448f8886905f06ac059840b03992006400882e839706ac08e81ca889f198c32f81ad03ce05640ab8786889b06ac0e543bf889e0efc2264f19834a17b41f781fd03793c5e0d386170832076278ac53118293c4e1c884150899) (ReplayFast.packedGroup 6 0x3a3c3d7879b189943fe74886a5008e434c45188a1121a242c47088050cae01943978023003e3a3c7428de121bb15c41988762a1b742ec123804721fe428473686a52202011c86d880f110a22a486890dd0905440685d8347008e3f146fa836f21ff3a4486988a11216201486dc0650046436c7424fc5808e161424188a1114a242c479880510463f1281ed03d1d19434632e86cea143011c3568fdf048637d41a3836d1d2242842c688a1114a242c47988051046060c7e2c0650006052a36cce87048e093c73686ad21a209021cfce89073e1b647e290fd9cf643e6355867d21eb09bc3674fc59f8a3a440c9806b101a234c42790f51cda43de022903f8d4640fa036c6dd0e1501ae035800100d943d635590fe9f8b1aac7e28e6d008a4434403880d121a234c44b887921ea39ec8799100a1eb43f40c986ab0cfa0e7417f87891d0a438e25b86cc9f8b1aac7e290d59cf6099c85ec36d04853f160c98fc50002010c0368df5100e16641bc890d112e440a7e2d109221a20344698879100e243444b8193070e0d1c1bc8df5073a0bfc87a90f88ed7008c23146d9873e3a2488786d91cd91c5e36e87248db33a1c35280470cfa435473d86d90036008c00f90a51d0a378486b850508fa154c38b876b217a120a3b5c57f0b0a37d4396c1951f891c5e023834706de439c6fa88510b0a060c442910a8db31a940238067100e203c406890d110a234c47088a9109e120c873823105621cb4748876b0cae1b6438b90e28e5b1a9411882b10e59435674386a5008e40c46fa90d50036007c8528de121ae039c0c9806b101e203444288d31152213c24190e70afe0d1c3c28175003210ec03a81e8a1ab1a940238067100e203c406890d110a234c47088a9109e439c118834f056243da34ec19300d6203c44288a921aa434c74886ad0cfa0de46fa858509061a7474686dd203e08dc392510f9d120e7c35690ff8cfa43a287bce910e5b1aa486f86630e5a195c38b87251d1942de85b8706a1671e1c1bc8df4873f3a2474590b321ee39b4022839f1cf64434403890d112e43fc7d784b71d0a008c2318461216a1574879855309ca3a3c6f08e911b160cc41ab80311bea065482e510d8d56333c666806b00ce060c0c5801b004642946fa8de11d0a12dc340847b08f2123c2a3856d09f2165c2f150ff808a201c406890d11a6225c42782330d463a447d784b71d0a43ce0118463216a15743c48e8f066237821cfd0f3008a064c0358807121a225c40688d3109e21e41cf8df521fe0d3c7488599220543fe0c9804504660e745d186a305fe12dc74890f98f123a121cfc045032601ac403890d112e203446988051216208443c880f110a231c1a6839ea1e701140c9806b100e243444b880d11a6213c43c86ab068e43e4119839d1bea1a8c17f8e9121fe1e2487950fd868e0d3488185991be943de35590fd1cf63f7c1338df50486010c0c1834706da01ac748880f100a161c442890b118e20840a685b912ae0ea487b8aa6a1fb43f4745510b918e16da87ed0fd221309947c45107905220d2882c27f07cd440e355848f0f0e12dc39b8e8521f63a3a87ec6ab068e43e46fa837106ea43f4880ce85096e123287ec193004643f40369029a052225a87fc48f02be266287ec193199e3334011846308c21574036855309ca37844068d8b01ce234c018887900320e7403b82ff07ce070c09a50f9868e064c021806b100e203c4068805121a2214469890b112e231c43c8821073f0e7c1ce82ff21f143ee01190b4a1f3010c0c9838721ea3a143c48e910b0e16e40a690f783ee381287ac139096e067c4cc47898046118c85a85531d1e19fc3c450f3896e3a12878cdb503a63812859d0b31d11434686890ef859643b674685211b6943ae35690e984ca1b3a873c6a5046543963568fdea1c73a34870c6a70e4940c60c0834d206201aa86fc6a50466120c1a390dd8afe1e1a859d0b321ae1aa41378aaf097a436e34086cea1af3a1c0238e9121a642f6450890b100a42f2859ce871d1642cc73686a5008e39ec0c9806b100e203c406890d110a234c47088a9109e434c241823304623a442bf83470562435a86cc6a90d9d435e35487870cc61cb439286570db63a32859ce870d5a42cc1338fdf048637d41b685850b422b02859c6ad1d0e011c73d819300d6203c44288a921a63a448598df506f243561328242a16704e40cf89992166255a869c6a10b06120a868c2cd1fb1433e21d90cd8c5e079a865c2a705320f9a864c2bb1d19431e44288a8a18b0cc409950c38f0a1e1c35784f0a183234c427472b8cd21b120f4c6a5093e36d46668e0503d20644317806b101e203444288d31152213c24182310a42160c158872aa17f0164736805b1d0e1a9424f80531b6a059c01f8437087638140c8806b101e221445484830a42160c395ce8d1d221abc3c586630e5542f603590bb8322381285cc709216f198c3ae50b58cee156c23150b384ca130a2d1c2ff0ec516862d085d10b453e9e02e8fa6a163151c2cf50af8e6e1a2c33250ad8aba118a855c0430296000c03450a982fe3812853c35721214296010801d1b15428e2418149211a2292850c6a10b1a120a84fd073008e427647680690707234c406438187020f5c1c1509b8092074c0a45099869e094411990270d8d425e008800d02d5)) (q (ReplayFast.packedGroup 6 0x1232863c05b0b32123a847c04d211d3f7e30185769d1315c423d42359fbe08d4744868109523a127efcfdf1d121aac44b82348afb093c02286a30af9428602e848ca07b16bc4d248ff8d361b6c3b888e111fd402e127834f201640fa40ac90b102921e62498878a063005c0674fdf9d0e127c11a489789261b3243dc84b1216201403147b98c4e192a36cc91f10f60f2a1bbc82311e6202a11ace8906ee08d436c805b1bea1aac13787b90d9d21e613786d48db3016c02e803f1cda39ec1278df503020d347e286510d463a443508e85004601a4403880d121a234c44b88790db11a8635586a09f8b093c81842359d120ddc85d82349d27197c36748c1a196036211acfc500a636d486391171cda40f401f826f2232228448588c1100a3a1c03280231d0a1a048508e910b0638147ef8e9308aa0eec80f90c90469428613790a0a2333a1c86991189f8b37d485491171bea39b481e826f1d0e1a947e283572233428474850c782ee3a1c88b8e6d0d4a40f401f911900a605740ad81951b6a38146f0801f00ca203c44288a9118e434c29084831d223a3486387851d1e1f0c2af8e930c7a16ea88cd1171cda00fc6fa911900bd428635490a0a2333a1c352858509062284485880502ee019406890a4a22f40f413386ad214143468688786a07b39ec743803f207a064c88b8e6d049e43fc88c8df487430bfc1d0511980a63a1c352803f00d6203c406888511a622a4427848321ce15fc1a3816f217e07a288bc6ad04ca428288ac67d00d940f6743803f033e0164029815d02b639b473d824f1b6a435474886a90d4a05dc3c3866300d62034469884f0462148481e51118cc61c92887c677221b15842315103817a2a22880c79b18011ee6340867f1d0a1ee474750ff849e1a9481850fd869a439a3e5c8a1121623042db457da07e1cbc3b887cb10a115e62bc85c90af9435602890d4a1f319fc80f50c78afe160c74886a91f6508d6352834706de08d47488851218e434a87ac607039143ce36790e98cb61c92871c90b1041437e32890d7869a08ca3c4c0350f110ca61b783ba863b0ca418e83e6a1ab434c47e903ea1831cfc1f350a18d9e1b5434084bc9fb315fc3c24c4585963f6247ed0c1114d1e2628284788db3064c354839d05fe1e2474286a18d02438a1cfc58f0bc50dde744839f06ee091c3338c450db23a441bb86a11cda093c73d8045048e199c3288e8711fa1b5425e90d30b06229c45088d31216213c40288c1214243cc22a8e051d2606447efc63d0b71362e162829b120b01ec14148fd9d22011433386530ca23a2c3388e8f0d9e1a9c8698583114e2284469890b120a20143b88e91008a0d1c1ab91011bea019400f8de1066206541dc46d986ee091c33390d88d430ddc12386670d5a090c36983470db23a4447e8e7b1fbe37d43508e850ce6362c74546a1896e1a8474348fd8d5a444236cc6ad06ee091c12188fd06da3a2c73d86730db2444c742476f89ee178a34ec04721a50dde32890df0d3a1dbc74883771cda0114886880d11a6213c119834f21f91dbe32890df0d3a0ddc7368045221a201c406890d11a6225c4278233068e43e48818e7b0b3240c46fa43778d3a1aac874437386e60ddc1f3469da1fe435c74390df0cce1a743b790f51cf51dbe736804721be199c328819300d6203c406876f110a234c33187370e7a22a44278e8f0906439c33b857f068e3a143c286cf199e333417186cd0e16119428184f7184e178c2d28627187d1a7686a8e87008e1a72874c66721d1437e74586731d0a3ef474390df21ff1aa486b50df808e3a2c3388e8f2166203c44288a921a63a4439b876ea16742ec035476f8ca2203c406888511a622a4427848321be15fc2c290b31cd90e7e744876f073d1ee60c18043221d1a860c186a11f891dbe3b7867d048e1ee4622c6ab0d9d1f2e44289068f731dbc47e8e910cfa091c6678e87008e1a846c586ad0d4e39b4746824f1cf61b5425e90d3114e2284469890b109e201485090f308aa1144702864d1d261f2c31e87b9188943ce1da83bb02ee019400d801f214a3784282812308f942861a38235056242841d484551c0a193474981910c7a26d2850c2e90552429488a48e1921a238432b4d8b8cfa436a47ec67d048e43623b7d0a10d563a2c12391131d0a008c8798e911b1639b4022824f1cf61dbc367867f1d1e1cbc2ad90b5113a225c469890d11fa201c3a5806505fe05dc1dc476f9d221a8c1a386cf0cb619fc747872f216a227446988e3109e241432b82350ede1b6c15887b70e463a326c5d0a121e63a4412391131d0a1aac7458243048244441a384311cf63f7c1af8df50b0e362a879c24722263a1401190ff1cda01141278e7b21e6225c4868807222b42ec03250ff8d56091c87f8242a2271aac25b86810da5362e0c18043199e33340118065100e2014486890b112e208485a846108c6052c74784e50aa6157406d8d8b1bc200c41988019026a01dc0e183e6a223091c1208193059636d402091110d9d43fe1b683791cf637d40c9804321fe4446340867f1d0a3a3c887c023221742d4884d02900c943fe35590db848e1b3a850ce871d16091c36c8e7b214239b486d86610cb21a9c3548e8d0db642ec87f510182ee3a447468e8b199e0ee41dd845308aa11447028e930f96061c3dc8de10662) (ReplayFast.packedGroup 6 0x1ec23d7c7910f5d1eb63c887ac83cb06b40f241eb835a07aa0f1c1ad03c51ed63c887b49e7b0ff479e423580b208d27ebc6b5218d3f5602c90e4988b01546224fcb886a3ff27e3c79320013e5602e8f949ebf18247af4fbb8a0211e27d2c5470b353d360a780189d230bfc83c4e8f894e2082746d0631d17030400c4e898d3216341194e87864a0f9a6dac0e72189233e2e283cb1b6a233a477c4a711dd3a1635a848c9cf715fc2454e6d805a23ba702c6b1091937d636e870690971a5c4258fc720e51e2634387889bc310c47a64db591b62202667c2ff0265214644288509143094489d484b909622841198483068e15fc0b84ccd88660eea483c35f07cd227635791309047227446988ed0d7d2086016900d1eea23ba406c6151fcd163681386c4846b0de47d241e98fea228a0a4c2350292091c12d8e7b03d2011c8928e8683d30524123823504b639ec1298e6d03d201748918df50d7209041658db51f120d946668e0503c6074c54441e9846a3a1c0a482531cda096c73d824703d243bc6fa41e9a15208d47438697094216342bf8483114a23cc41188a1121620140a482531cda07a402a8db500ca000c41041e9846a3a1c34b84a10b1a15fc24188a511e6208c0a482531cda091c0f4800302960d1c40641e99d0e08d434b84a10b1a15fc0f484829043426c702458d846a3a1c0a482531cda096c73d824721de1632406cfd50479163611a8e8709421a5c0a482531cda37d42c680551b6a060c2c284831142381448581d3100a428c00180648edf0db42cbc6b7047d16366fa82351d0e12840a482531cda096c73d82470d7a42f4748858d09862fda154c24304820d7c7c141e99142242c4028064829308d425989071cda011411a89071cda1a6441081e9199e37840a48df50b22165c1548e850ede23b4469880d21650aa611a90bb213905266678de10292241c73682350d32060c84e8e851d121b1439586670cd63a2c74782a9214a01a440688d3109e429c86e8e909d13060c8574ccf920e39b411a8699225e44aa483c821029207a42bf8263222d23be33690ac904307a42bf82350d7a3a1c2618697008e120c45388a111a6242c4768805223e44ac7478de120e640343338e8500723a220a4c1e90afe08d473d81932286052401f8045008601047368df51b6a1ae42cc82cb1d2209141a39133120d052673d9143032608d40f48149104216442cc85971d221a5484e8e85215e1dbe01c8235199e3334362872b0cce19ac7458e8f0ae211f47dd876e904339ec8a1823503d21af4410848700ba20961388aae904307a411a8e7b228637d44128e910d6a05240c9837710421a4c34c8e8d1cda0b34122877d0e4d208611a909d228e3a121bbc193215d052673d9143046a07a46f0912b101e221447781490b323a4434a86c6829307a42bf8e7b032608d46f0912b100a242c410880d11a6213c8a18df5104a44ec1bb80dd1d2239b41a3814900ba415c16590f083d308d4808903f03d23a4434a8fd7032a039c836805b217e1cb47368347008a08cc428888511de3f2a836c23503d23a4435e8e870986160c5fb4fd783d23a4481f90111bc2424474390bf1cda011481f81e91d2237848488e8700b608d4895880f110a23bc24886b11fad0aa611a82a90a0a41b438550bf84c6448a848c04721a6408c89541e9a07e40441b790911bc20654396816f007e016c02c8053217e3a1c0f48e6ca123404481f836f046a424474386b500b63ecc7ed8e8f1cda19ac34c911b808a1b1488d912aa123011c89a912aa07f37d40c1901100864244736903f00d544b67ad8444a07f08d434c880f101a221446988ef109e1b14853866b1d2240fc7475091a02208d435e8263225a3a1c2618585155540fe11a903f1cda1a64407880d110a234c454884f21220d1c7d986b522523a1a81fc6b706da3eca808c2351cf6064c8a291491cda1a640229011207e3a4435a914aa07f01140c9903f227344e4425514b846a42747429147215f23b4469880d00d54276011909d201940468a48e6d008a08d434c91451cf63784895880f101a221446988ef109e403481f8e851d221ad48574551a022178c0778550904b161c4125149a28a3e5e02e8f96a15f203c44288ef046a1b14395866b1d163a3c857906d8dba3f5e7eb8e8c8adb15b48365147807208d4362872b0cce19ac7458e8f0e6e15c4857847d0df21d728a2ce7b2287064c743913500d520961a88181120e221441249078d2a241a8a0c2bb046144fe33586c4a27b1ae4247513b8d32435a6c5c6e11b1544e6485880500d543be1b580591fb608f435990eea26f098c1b583baa26b08d434b912f901e22148975133910a203c03551318f861e02897c8ef0d8d43b602c837920ad3f5616582cd21d9241e47789071fa9445e11a84b31f12448c1a391171bea22140c18825901e20948555117920e23bc11a834706da3a4434a8fd486ef010c8958377222d3f2e80686c51d0a19ac74783311f9544b67c4836d1d22161c560512b803e062c03451298b0a120a893c05b0915449602280431cda37d4891c36b1f1101e603c85e2a243015c248511f8cd641ca86ec7370d16437285ec6b72179411636e9044a23b1b7c2f15061901e4184361511ba0c2203a88cd02900d1445e06e817d0295165612386d4873f16541cf50c98926))) (q (q (ReplayFast.packedGroup 6 0x1944038f8b21591b4e34186d2a2af45cc782801b001a455c75e824b1d3e00ec01b8ee91bce460477991870a2a3bea8c7c1871cb5461e8ab8ebd230245fc779518589720d128c0c18b008a01944038f8b1f623bec26f88bca2af31146e6852122ae3bca8b9c01b001a096474f803b006e3ba46f3917323023bca8b9c66d0956096474f825b1d9e094c75e82471aaa35448c291230d7237346fe82a9008205e4150832700ca087c403868d1f1644368868f0888a3091c7838d551aa245cc6cf8451230e3a7c8ca8f0504a6096c2508ebd1d9e463c7795195848e464624986d4a30f124c12c824b1e0a3af435691771de601747d751778936125c77d9083a1063ba2228d18722ee3c142288e9f0496095475e8ecf1faa45d46fe4451848e35546a886830446088420291911bfa464c75e824f1d9e0a5c228519380b23782228d1911bfa05dc6aa8d5106360f9c2288367077546460c081791d9e0cb46f35177848e35546a8825304b6096475e8ecf1d3e462c02e805522ed462e8c682a90cb2088c110831b052e3e0c1f383650479461e00e82471aaa35448c08ef3230e37340208065100e20448c58f0504a6096c12c8ebd1d9e3a7c8c7c05d0d720aa48c6c2a1064e08728c5c07123163a7c1258ebd00ba455e28d9156a3171aac00e82470d060884142809109a6462477484df1df612e43685189896e11e28c3c01d048e46147828c451d7a092c022824f1d3e01947678683100e088c7c5832f1e12444c85a8ee8a30b015c12382531d7a0b2c8c1c6b90481460628a8efb22ff14848bec0d51b9945ee1118221064e45e614b83e6a2e745cc74f824b1d7a09647828c451b9a3c1c06b851b1df545de77985211b9945d60bf8e5aa2e7091c8bb8ecf22e63af41299174a2ef091c12d91759e0a0a8c8b05173848e35546a8917185560a8c110907d0cb2196c18d82a91f06004c11f828306ca0f9a155c3270555435e016830b041d013602690d6a2df1a34111516da28a23a28b5c2f308620dfa8b4c5c70b3d459e055850aa2cb048c793516382a603c28b0c6830441457e31d8e5aa2bb1744323515b805e19ec856830b22b3227c3fe820ea2af3ec477d42ab855608728aac5850932120a8a9c67b041a3dec2314de18d5a1a0c121c2430482088c6f08220a2a31a3c11147bba0aa1eea8a7c68f044145361518220a29705f48a4c04f0b0a1f2a0f4c0dd00e200940f4804e91873f9c33788c2a28f00bc10751459f6a083a8a1c5171de5207e40f8844a253046c203860b089943d633786c4999f00bc231820f0aa6333a746c69904a608c2736c86f06b9144602282532255142e28585cb0a2122763e1889c917b00b487a477181ce3a3216cc2d91cd9051e06e817b028d013e02791288dc31cbc85a8771117a226a14fc3e7053e1b8488b513b85e60cea17dc2fb200144d613f8664a2633dd436451258ae211f288fc65f0e0d445e03b8282a1ff26dc87ec5ad18653dae7b5901ea027137480950f58aba117a878c43507cd22968698583114943be1e881cca1cf19a435f50e586c205c2450c04d1141437e47486bea1bb1ac424850c7887643163178f28a1770d1c74450b98bfa141a859c66d1d1142a608b80f0a00700a480150a58ba6192a851c1d31289427e21681e2914b229446285b8a13b0bd4078509b8c0642662ba85d90a1142562fe85092123174c32346c98d92194436348df8ae2237a836c62f03d5418e2668080801742340054f6588623d92823c4df08c1402e7ba90098cda1b0a47ec8fd201d400e26f90129feb1a1c23c4f6d812a006244ecf6d11393fbe3148f289ecf0d1c3c54f438c0207227a0c2cd1cdb1acc120491f903e002a247c6ab091d244e05c87f4921b17b47f742a984c60aa2485c6992131242602290949207128484f490183563d0a47ac045201523ce02890fe91cb127488f457d869e15f2471c04d21bd236e02890fc91b303a482348d38f1a3fd2468c79120111ece3d984f0919b14c480148cb8c063d9a0dec1a50379075e0d381d683b7069c0ed47a18f1a1e820dfc1a5037d07060d281c0837706940dd48c987123d020eec1a703b907660d381d88f771e3c3dd47c18f1e1f023dec78f0f791e763c6879c8f3f1e343cf47bf8f1e1efa449c4a71cd9039644980e4907b224c41e4831912620c240bc8db102d22c646d88d8910b236c458480f910a203a432c8d310c91fee46987fa914f234c45348af91ea22ba3fcc9090ff121ae484886a90fb244c43e481992262062456c913115921fe48f887e90db247c43648bd91e6240a41fc901107d204648688108a8b242c2a242f192160bc23f8c90b0fe1195e47286569177238c32b45c591a21712440c8cd0b8921fe46485c490fb232c2e2454591761512432c8bd0a890f2e44083ca903721fc1e5481990fa0f2a178c86505e1039640d80e4902f206407247f9902e0392005c7f900151fc63f8800a8ff71fec005505f8f461a1485c504b8cc61c2281fc1ab21e9409e3588488a0231804826500f80a2439a34ec49f0d3940063ca904a9ffb19d482f4fed8f223fb27fcc6211ff13f9e12b900e988310b46204c438f26310a7edc0591fb503c60d780f08e831e543a047c98f261f223e6c7930f991f3e3c987ce9e2f07dc78b41c78356071a0e4c1ab0391073e0d581ce8dd31e5c37447b18f22) (ReplayFast.packedGroup 6 0x3c1434c82531e0e0e0c47691f885df373417784bb21050bbe04684e11de6127c1af8ebd0d4a1a0422886a71b9a01c400e803901e601046a78d5308f2134c36882471e0e201c40288110fea1ca480c8091011e08c4807804f09060fe415982b705de16043fc881a89c31a0404684510d4e00e425b847b0ace13842e98faf0912016c2cf44e1811a1a0401c84b708f611443538d551aa215b436884890c560b7c393408d86be3af46e680411bce007c43c8ecf049e06240318807028e3e2c6fe808d0ca21a9434c8ef31e0a016c8de81b9803e12a4856408d9b9a01041af8ebd1bce007c43c8ecf049e062403188050e52201c40e8f8b046208cc15982b70692244c782808d1dd2138477d84a522b642b445e8e9f0cce137c13581b91b3e1586019822089c311443538189003e035c72d8d9f036a1384784867f112e407c135915b1d3d13862b0830f021502366f3835f1d7a007c6e688791d9e093c020818900c62014394823312263c140468e9f0d02114435384e123d9023634084510d4e09ac04686d12107450c77d49139b9a379c43c8ecf06be3af41278041003e062403188050e5208cc4038fb51fce3a7c4898ee9011a3bec25884d7870623b436443a1910e112a046c68f0076007c020818900c6202c43b8807103a204406b8e5b1b3e06d4038808d011e0a1426983a108fa0e2426b491386be3af443c8ecf049e379c00f8dcd00820624031838311da403228cc7c70879051e40290e30e52201c1a680dd045e244c0a343a180760e8483744e1900e3ed400f845106163f9c1078f050cf61a9c84144d78aa6042a0dccde7003e0d7c75e88791d9e093c6e680410312018c40388111a9e354c14282a31b3e01c4048808d0fea135c27081b901c2220c28c85c4a3fb0c2c10551fb86be3af41278dcd008208c411786a5069a3bcc6fe84b9235921e66f388791e0a0d7c75e84b30a220e0c476869904a6007c4038f8b11de3ba48fcc6c523eb199c337866b1d3e3c2401d91dea3bb1a3c8ee487983160d7c75e91f91d3e092c00f8dcd008247d443c8068a3eb09bc8c888071f16007c8c386670d0247d28fcc45123ef1a0c136901ea3eb42b477451f3806e46da667c67b199d47c63168f28912f19fc44b51ef8046154c25484628e771cec17e409d806215c400c847d013a04d28f6cefb0d9a450e25b914284871a3c01d824281ef3e2c00e910d1022087c111828500760234774866d08c603dc3fa510d8cce1a3c346910d1dd147ae01b868d0672088a4d9c531136547a601a8476a3a31a3c01d847ca1431a5c25080210cde474a1afc35f214145ee372828286bf114416686b321d2114416686b3048e0904006823f1aaa35448e88f0504b609647678e9f06ca0d7c8bd51d1848e461e80f8450a143114416686b321423c14132901f21d211428b8c493092e461c36850a188a21acc6e691d122e2124c25090a11de545c60208f071b3e45c474f802100cd45c622882cd0d6635546a8825d054600cc120822122e201643478ecf1bfa3ba40c091e7804601a28e8c451059a1acc6aa8d5123a23a7c12e8241047e00343938725086a196c372822104460a8481b51d188a21acc33791e31de601748648451059a1acc3378021100e3ed410782ff23a23b3c8bf8f0923c63bcc02e880b23cb231422884910e4a15fc331865b032616dc2a98762a3c70e0c47684a120e54786331865b0ec547464038fb500423f741428451059a1acc6aa8d5104c608fc1b2835f0e4a0ba4372845307cd466600e8066a2fb4184783c01d0082019a228cf0708a1448e12f912288a34744228912fa33201aa783d1d11e0e45f4782869308a244ba8efc269065e088a8eec03b08f5476e021801d23b323b48ebc38300cd475600e869323a7418403351d1a2fa12cc782481f903e083a8e7c2bb1d1947360c9806aa39705e403451c984d2471e8cb8ecea3831a0425d91c0a38b00ec6f051c38072237a8e0c0351f7546fe27688af110146f67de8ee8a377411c7744de184c237828c4c681231146e600d8021003e3a7c6f391b784da1a0c8d0c32d0445460602e8fbca2ff0c348db517d88a23c1c8cf91811b3e00748bf826f04ca3b3c75e869f22fa124c8d08dcd057608c4427838300c614840c08ef31bfa46b602d8faea34346847799185095e3bea8d0c49b235945f6783917f04ca3af48c08d9f233e11448d08efb22ae45f28d8c67b08c146163559184a2af1a7c00e9156a3433c1c8bf82651d7a09ac74f91811b3e007422891b122e614548d051b78cf2083a8bfd17f0da946d68cc8068a2ff45fc74f91b52363124c8c08d9f003a467c2288f0700ce201c7c5904723623ba2823c67b208d45fe78391b30d563bcc28a917f1df546d677d84b91de645fe8bf8f06a3671a0c36751b1896e145477951af89761b428d6c0d51df546ae26586e8a3531aac36851a785e60dfa8d2c89f101e019a8d1c01d00c546867798dcd0d560d127e4cfc90739467e02280411d7a31146e6519d89723bca40fc81f0211460606b9180a3371a7c11851998322396a8cbc18f1cb5460677d8f070a3646028cac05d0551461e3408ee8a30303446e651738d3e01148abc2bb00ce40bc11844519e0e114400d91731e0a46548ab8d9f006a00cc0188ee91d3e379c12582550cf63af47678c451faa37346fe804122ea)) (q (ReplayFast.packedGroup 6 0x88c19691cd1d9d0cd601b82ef096e46dc7748ecf053b008c0c98105a23242d205cc0091de6114435880b91dd204148d98f04820b114404682d91d7a011417780f7803e44ac81488ee81730d7c0048ef308a21ac404684910afe381416c8ebd008a0bbc25a8efb031644ac40588c522be16e2004c45101720bbc26481050012379c01b91eb065a3c24111866b0885002608284c908a2023416c8ebd0d4a0114177801f00d2201c4029019090600241978f090cd6240a004c619003e3e2c8868451011a0b6475e8045016e1c4c6a78d53044600ec0198ee91b3e19b4231900301ee15040048440820b1324228808d05b23af4352835f008a0bbc6aa8d511d9e0e042708de7003e01a44848807100a0e0c1588f8b103a1ca480c88ed221a403c24183470afe44fc78487c70cda3ba401d822304420bfc1918335020a005c39181df02e9041600f808d1aaa35440678fc303be036c72d83e7020a0a740da8d9e8f8f0bbc264838109c2379c00f89028e47003c03d8fbf044513861af82ef011a47ac0738f090cd6240c011801d1dd2367c03a8fc28993471c264832d09c113260bb91751bfa1324270d18f1bcd13261af8451011a0b6475e804505de00dc07382230cce212a1afc08d00a637f48ba835e88871a3c774802312050d7e04680571de60d7c78284a108a20b6475e86a500a637f4177806b100a406402744419f160114011866d0fea118c23084c90bde149c3ff88808703114404682d91d7a1a946fe80451f8a3b3a1afc683230d0bbe0468451048e0b6475e824b05de3a7a16cc05505b10bbe123845104a602e67828683203d02361af8ebd011a02e412584e1006e3a7a05cc2ef1dd2008c1af8ebd1b9a010422888df00ce201c7c590b51e1244bc05c838121f23c1205cc2ef1dd2008c46f8dcd0082019c4038f8b017242d4784912f06be3af41c0826f1e090e061c188ed040b1a64362420185fe083a05cc35f01720d1c39183808173080422180b9139e3ca44e7808d01ce237c6e6804105de3ba40118067100a1ca41af8ebd08a218bc316817100b63bcc352823105621c9a05cc08d0886039c09c8ecf11be373402082ef1dd2008c03388071f160d7c75e81771cb642d4784912f122647bc4a7872306960d2405c88df1b9a01041778ee90046019c404883f100e3e2c85a8f09225e023407391ef1226253c1af8ebd070623b43e38f051016231440287290d4a08b477991fb00b63bec31d82030b7207442bf8174817311441af8ebd05de3ba446f8dcd0082008c033838311da1f1c78286a7100e3e2c85a8f09225e118c2aa8809107e201480c8729011a03cc6a78d5304620acc05c863b0b4a3bec241919d1e6d02e61018205017211043fc47c78d324032391c08d11be373402082ef1dd2008c03388071f1642d4784912f23de244c07388050e520d7c75e900f21663bcc782805b0a323ec406c451980623db409a4443833e3b3c1af8ebd1bfa0d340c082011b9a396c0f190a284033b3c46f8dcd00820bbc774802300ce2014394835f1d7a11441008e5b031e110c3918dfd069a074c117894505621462391c4430402114480289ce8a3310ec393444388a210c421a8726840308040cf442b8afe1222100c17704023b3c46f8dcd00820bbc774802300ce202441f88050e52201c7c5808d06be3af422880e71cb642d4784912f122647bc215894f040a080c22181d11e1a0b4428c87c7068e08cc85986911e0a1c8c33f8a458cc61d8a4a7c08d0366253c09a451988a208142218f0d05a21462215c4510c6218f478687c70fd908062288201085610bc39349cf811a039c46f8dcd00820bbc774802300ce201480c835f1d7a05ac0b7805b0afe3bcc3528482922744bc46f8dcd00820bbc774802300ce201c7da808d05fe244a4a7c2ef1dd2008c46f8dcd0082019c4038f8b08c23ed4046803700623a7c6cf808b04190806767843f129e396c0c7835f1d7a373417382e1040237f41c081e3069a074c52242019cb6237c6e6804105de3ba40118067101220fc4038fb51f16023407390b51e1244bc8f5846123de3a7c106820f05fe04d40188d9f0116080405e89ce929f3b3c72d818f087e237c6e6804105de3ba40118067101220fc4038f8b011a06cc100820505ce0b844a7811d023642d431d8f091df6035c7b98710929f373405e894ea25f0bbc774808d0cf619b474f8f05210709ac8f547f990361fe43fa4913841e0ce474f48df85de12a477442ef811a00e427082ee856f19bc01086990082201c4028fb50e523f741078e8d04660bb41f982b3056e21e636c885305251386046835f1d7a092c12782531d3e3b3c8db8f0485df0bbc6cf88791e0a470477d84af09c121e625984e1a25e0d7c75e8dcd008220141c1872911da237c78286990966138411991f510f23b3a46fc80b118a0bbc6cf808d0072373422886a70d02470477d84af0a2e3bcc25b847b0aa63ebc244805b0afe37f40c185b689c30e0c476835f1d7a1a6425986c485df023401c835f1d7a37341778f0504a61a6427088df1e1219ac259917c89c30d7c75e82ef1e0a1a646e6825309263c1c4028729008208cc1c188ed10f2138476748978cc2444243cc35f1d7a1a64129808d00720d346fe86c501ce199c337866b1d3e3c2419c8571044a4744417813489c30d7c75e8dcd05de) (q (ReplayFast.packedGroup 6 0x1d0c51b83fb0de217d404584ed115e245c46987d3184e17ec32485d108b12b5617686d889d7189432444598ae615dc22c80f315aa13aa274c5ef07e613a437887470f42245c48c88af1002139c6a9845b143513a62f78bfd1472116c0458d53153213a26a9c3f30bde022c08181c09a9f03247f74c6b8bf61922634c6010802035c0e64ad59532070255ac6a70da12a66457882c910b221448c49cf8d1a087a4a7c917115e13b24a2c0a70399244e2bb857311bf00e47fa43199ef20c6242ec6f1188d212e01b821c8ff314e460a46c782721da41bf456994a2022c4e344538de217d44698917115e13b4273808b08b6289a139c42901aa3fbc54480d711020b8417382e501aa14e429d82730fc21f8c36a870d0ad2114c58b8c15146e022c6b686f109662ff22b4c70d0e4e1b1c3fc88df117e02f42b48b488ff335ac6e287f901162d2438d8c188ff32b5438d8b1a8d8f1c344f289f7144228e405e884a84e7035c17082e705ca035429c8273122622042298db11b9235bc51b81ed0ff2022c54a86c712c51fe655a899f0d8f096c1d48dbc84e7035c44082e105ce0b9406a85390a7609cc42e89130d8e36ac3fc8d6a92270b9c477c53b0da9237e05e8ad4917f02f45af485d93ee02f436a885c910318047be485d9436275c4f28a2100c224dc2a884030e1a28e4425c6f11b851fe60da81ed1b4a212c045899f156a15441d484031b761c343fc8c1690972a544b185510752100c6dd870d16321fe612a8dc30f3636dc8f58dc68d8f1b1c2a88563017a2d2456a89f712ea022c0f68d808d8f1004201870d017a2d2456a89f716be15a604586f11b2d09ce214827308ae0ffc20084030d8e15a405e870d16922b544fb8b5f01161bc412d8d8e8d8f1c343638ab5152a275c56486d381161bc46b646c784b609641298db31b72168e10f821d0cb200341204569817a2a62229c0bd16b909ce21483a908a62b1c2b1856916ba108c7fc80bd107231a4635886104a60af46d38273120d15a64db81ed146d158e30081cc8aa310a41d4845688a3010c02280471bed0e06022849f0d4a01a4811848285df45fc1868fc88517210403541c5805e45fc7bd90b4836f17242b48550811b00c409a81ab038a178a004c451011a002414581b7066a3bcc17786a504ca3af2177c6d30ac6168c228808d036e0cd477983810516002417780b70e26353c6a986c7100e20147da8729041a083c1f98c4504de034475e8ecf1b3e403c1188301050e0d2c22046d38ff2379c2b181b70cf619e477491c31e111b1e36985a30516002413786c71d9d1fe6004828b0ff209bc76747f98da6158c2d18451036e0e0414582ef0616062403488071f6a083c33390148da7114404681b7066a3bcc14586a722ed158e1458563001113860298f2a836f124c1c081b709c2168e14580090042158e1358e9e836f0a2c2d184b71de60024177808d100a1ca40db8021003e00748dc8e9f1bce367c767826100ea3af446d8dfd00a6039c7e145138d4a08c20dbc80b118a202441f880520321ca44038fb50516168c25d8efb096e3bcc22c849307020024177808d08a2353c6a98c4505a609bc1358ebd1d9e3a7c35288db201e064c8bf84831bfa0d1c30c85130afe160439180d103a2367c72d863b040606dc0da85bb10fe22fc2b145a385160024365849308a21a9c177808d1dd2008c169826f04d63b3c74f867b0e4a198c36388071f163ed4231917f041e154c2d18f088d8f0e04177919700d10e068cf828b80120a2c74f8381008a1b1a1c0c3811de61b4c6cf801d1e0a1144358808d00ae432417784d700cd110e07482fc870302341c0801d08851f1e1c188ed227d1b1e12e8ebc87033c14250828b1d3e0e041c188ed0d8d1c8e029903102e91b1e1778f0509421a5c363438185de01a48e48008817319bc0108807100a3ed43948fdd041e3a341f9827501710a2e78283811de61284023802105de1b4c6cf87231d7a40ac145472385de128400482631d9e1c8c8cb806a8e4719bc17791e28da703440464381811a0e0422144e185de46d21c0c4510d62023402b90c9004200241778381108e0e0c03581931d9e098c75e84c9808a019a1c0c451011a3c143588057219219bc010800905de083c17f828b1d7a098c767917f1e120e0440591cc870300241318ecf011a114402b82d30d6243248f2428b9e0a00841778fdd050e0a2c337820f08a2023405b87131a9e354c02280b923ae213a05cc699008a3a34264823280130bbc04680b708a21c4c6a78d5305b23af402280091d3e008405c8067100e20147da872901a2367c1c08f050d3219bc7ee8e8d0466083c145828709930bb420e844087031144046838101a2367c05c82d91d7a011417780091d3e008403388071f160cd425c84b723763bea221c0d11b3d0e06779838108a2023416c8ebd0d4a02e40048e9f0042011417780b70e26353c6a98067100e20147da8729041a083c807823107e60bb420e82750883206442e82c08703002474f866f1e0a199c8c3435f8c4e1f3205cc08d08a2124c19a8ef3094202e4782433580ae381205cc4510d4e45c2004c45106be00242498e051de6128478286a70da5002605c8de723d63c24228808d05b23af402280091de60d7c70283351e0a19ac34c803705de1b1447488ed1f160e0c87d8ee90d1e) (ReplayFast.packedGroup 6 0x3c8c224525180ba460a55bc8890889223642b888c952f2a5c0458ab6923f339c64e8d2119fa34bc352849b1f89042648f8108a49f19f436848f3893e23ca926c1830b0a0e02870c6dd21c1117e814845ea4970624185897ea4931ab413386ce8a5319f4294870aa41f00dc9075247808e409434e52458afe4902921c6872485428602390a0a08b1abc822524389fe01b2920c047090548fe0d781ab006e04ba91ec339026948e63439238a4771a5436247c78f8e019a91cc4ff08f148d60238255246948de1279235832601a2387c65f0e1d48ce3fe8656a4632e3c3eb8b90a45f160c1c048419082018a145c28b1ff948b627284ab08c148ae8d28460a4531ab41205227836206b40675225883211223e0c7c106a60afa468c605081223423e5c5830f96434a121c6b900ba090a1d9c129023a0eca911c32f043d488604581be953314c42f4808b037e2a64276521f8d0e1a142b9521d8fb617ac7ae879e911721c4445521b8c0e01f403a85e307aa073290cc5ed0b65485e7b98031236948560b181670031484e30a878f034a17b443e52118a8e15d2907c33923dd13b62f484eca41b1d443ab8664a41710cc316816903cd482633086590ec5481e26284bd0d561242902c43302ae078a901c62d02b20792900c62d02b2079a8ffc4250e363cba8fdc43302ca078a8fcc42d08761fb28facedd092e3baa774c40f0f61253e2fa894f1dd13b963068ee4a36b18348da4ef387da3bca74ace9504a639c28f7c68d044946ee30691baa3db18ac3e651e5823a40fa851c407214513be0d38621098e21fc2ab84eea3c7150443f512f8efa44ba8ebc55b17e547260ae819ea38f10e43e751bd8c023d128ddc11b236946e60548f72a36f17fc31387dd0c9546d6207844ca33f02f438d82c0a33b14e483a5197815207228c7c42f0fc245d28c3c71b1e621f028bec747062d45de2018f8ca02b188c213876d202945d61ff83ad08ad45c602a823ca2bf022c149515b84ea08a415f51439fae44f41be512f82be0dfa888c4270c461efa886c6270c9143264358314a18710bc3ef8456a16718ac62150a38236071a832c689044135160798d44a0ab0fe46a987471062246c7744a458d0a29143854c698c0231a43dc503186d601647d1502b8e7e110a80ac1450f823c7c0ee47b98fc21ee2802c6d910a60a427dfcf7b05813dfe02c823c9efb1a2410f4f7b9076218a79bc22905793cd618281c09e57245418a4f0d8bf613aa784c0f3038d216642c880103813c1634686890f693bee0548f7e9de709d41494ee98de217d43d04ee5881e3e32469c5f511a53b3e20781ca9d7b1d1c22c4e9f875e068272dc6250c9537f611c90648ff71fec45d4df788361ef26f3c395203537961fb87470f39373602d819e9b9714e42fe86469b8f028c6e34dc9872a111a6e3c0970031370e179833e9b7b14e4055870517d936ee2e9850c9b7314246dbc68708f536ce2238da79e8e1e7a273c4c709cd369631387dd0c9111661fb84590f39367e43888369b371a2c23c4d978d6608fa6b7c40b1add363e2a580f09adf18044a24d6d8c4202f40ee4d5b8a8e16726a7c0a71ee535163a1833e86b708a41ad4c41814e071a5fec2730c99149e263852697db42442864b7782460cfa580cf350a4d22fe3148f3891731e3c3b682ed1add22de21b8d4e916b1ad4244458b817a18843c7871b0a4e22d445c87ff10fa20f449281dd0b161f02139c2e504e522ae3f18c4688a7187c26384528ff31c6c3df46d38eda30ca2d9c0fb037914a632f86cc88b3245418b44538f7e22dc29342738a7214ec296845904e61f4c3f18645188e30541ff85f508a6217458b88d3122e22bc37885f5098e2ff2229c453039a020c58b85f50de2234c48b88af09db131c27644538a52245c45785f5098e2c5c378845309da022c50d45298bea234c58b427388b20ffc13985390a7614b417085b30bf6234427587f910ba22ac27885290da62ef46258a8b160230d4263861f083e22fc3b68527116e1f02294cc1917522fb45a48c0f14ee107c30f871b09021db405e87c1116e14a2455c5fb09d61c9c21786270f9a430c357911090bb04a422646d38da61fe621680d51fdd1b4e06a84f10a7216cc2fd845907fe234438682e10ff2035c36947f98a7216cc2fd845907fe234417080d70e1a21722d9c52d0a7614e422c82e116ee18042ff87f91882035406b870d07fe16cc22b842f1156356a42ec85d1a8a2d726adc6d3189516ce1d689b717f616cc6134c4181aa31026aac6f114712dde275853b16ed351638d8dcb1b3602f42b446d3951a2c6c5b08a3b017a1b4a5bbcbfb184e169c61948ab982a22ac42ec85d162d22ae5fd87b70e4e1e3c3868b17188e2d7461383fb0bea187c263871b08b6139c6a28ee5115622bc7f5887f122e37942ac87a096031c6c5af445984e62eec22c87b3189211643f185ff09d6116420187e30bfe1ec47c686850a721c2c32f853b091230cc139845908061f8c2ff87b11f1a1a1429c870b0cbe198c3d9878308421e3c17086dd0a76186c3b68d6d16ee2c045a28d5507e60bb413a8d5b1adf41543e04d6d96ba35ae38d84811de9355638d8b4488b314e460a8459188d13a63b687bc88b32c5c5c583fb0de217d4263853b0a5a31a427484590f42245c4578bfd89da022c51b4459898e))))) (q (q (q (ReplayFast.packedGroup 6 0x11c0a18d0f01f2335401780bf09260c1403241d3a05244aa039c1431a1e03e466a802f017e124c0398d2f097234e412c81e903a601a4182c1911971074e1828c8b01f233540398d2f017e12e469c82590286343c33d802f09260f942f081af0bae177440383831f163ed4476846308c2083c7ee923b0aa60bfc6a8808d18be022c06a8c75035606b47f18cb9193a074c4e441e980e634bc02081e8860b03e466a80731a5e02fc25c8d3904b2050c687867b005e124c0c590ad2266227a07cc1431a1e02fc24980731a5e03e4006801b006e322c1828d21097234e40c58893113e203c288806500d6339c020824723060b2c63a430581f2011c01b8c8b003602fc249818b00ca02fc23f8143098209ac341880520321a7426a40f981f234e4182908301f234e413580bf092603e469c80731a5e12e469080471916062c0a18d0f0aba1a0c3e584d5a1b23542182c0731a5e02fc07c8d390972348402381431a1e1a0c2498d4b21f6225444f9019101e1a746a886a9060a322c86d912a860b02fc0398d2f0972348424981431a1e352c87d889520321a746a8889f101e226c462855b0bba173c2b98047004647cc91f8cfd02ee48dc03485b719ce091c2c28235193903e60a18d0f0cda1af405f8493035e06ac0d88023060a348407c801924be00fc02d80f7193a322c0c18069100e3e2c23190fb0aa648f46a5430582861af405f847f09810ade34691de83d3035463a414380e634bc0a180d718bd050e0398d2f017e12d46908047097634e434b8493035e06c40a18cd51f860adc645830524be015402c8c7503d23272182c0731a5e02fc15b8c8b0316050c66a868f007606c40d78fc3003a12d46908047097634e434b8493035a01a440283830e5240644769241009e23942bf8c9d1a960164673900f068e477c0d0816e856f050c66a803b00e634bc05f801d096a348402384bb1a72124c0d781ab060a0adc034838311da23946a583118ae248f215bc68f007601cc69780bf097634e4123825b056e088a182c03b035e06ac0bb8193025a0ade1968cfc828700740a18c8b007201cc69780bf003a050c64584bb1a72096433784b51a42124c0d582b71a96239447491db12063ed464e81771d22083a15bc143191601cc69780bf097634e412c866f096a34840d781ab0ae204bc0bb8902828701cc69780bf097634e412c866f096a34840c58902817f050c5fd80bf18ea015c15b414d8cf20c4440f40bf97f6050c05f8c9d00b60ada05fc2031a1e050c00680731a5e02fc010801d19aa317c3478fba817f01cc69780d7028600fc26a8247197205fc031880521c6074c1828139016e017c6738bfb18be01c405f82bb1a8e1ac4244857f029a0d3467e826f096634e226ac3050272050c05b805f0406343c26a911324bd13560d68cb903a6292a182cbfb0286017415bc49f1a41080e2548bfa83ab1aac341826b0da1050e0a18d39034712cc5fd414380e634bc7d88d210173127c5fd4093892e2fea039c09318be01cc01a89d318ea02e466a8c4f0346008402081d5028603e4673926300ce0adc3508d38828f051c03141d593a6247a07cc1af0362017400c407393a631d440a80b919aa343c33d802f0a5a173c2f0850713a631d40498c5f189e068c0d581b1094a01040a180670282201c40482851f163ed441f80b52362118c107803109b613541f98c8b0aae0c1407f810301f21fd40398cb910f20a4c0ea8853040618d443f4143848e02e466a824b04b209546738d39217a33f20a0c67b005e40b205cc09318be14b42f081af0356173c0d880330172050c6908141193a014c28b8c748283050c0a0813900be274e04980d118bd050e02d803f0126317c2968143193a12bc0a08ce704d634e434c8fc504d233f20a0c14100aa017448fcc75102b145c6904143854600cc2f081ab0b9e06c405a914f0a0d05060498c5f036200cc0d5852d0b9e17840d780b99f86141c15180b48127205463a9263012649646734093808a089c05c881518ea050c123824f24be33f4341809300ae348428a8140812702e48f98c8b0d0600740d781b11f86343c26f8cb9036a061c03288071f16204488780931a960a1491141438172205463a852d0bc2173c041850d035e06ac0d891551a72050c7e1826b1a1e137c4e98019006e49a465c4143803a0114033880520321ca440382270bc2173c041850d035606b402b80531a42327448f86a5201e120c1368145028629244e180870fe9455600e804500ce201c7c580b9102a31d429685e10b9e020c28681af03621af48018d0f1f863ee402b84c28173007440a8c4f034633548aa8d3909620964337926d19ce01148ea80b900cd49b640a8c7524b30b2c92c5155902a31d48aa8c4519cd455666a926d1a1e498c1258045003a205463a8067100a1ca480c8bfb035a12dc69086a5201e45542418231068e32742bf82b10e4549b600e881518ea1294823889f188a203c673804524d7092c0335269836a322a85ecfd50d5a175c2ee805d217a499e2cf8490a4cb01641b5823ca4c7126c25884a51a4234e43508d0e902b02dc04187f18a5a03620a0d01f1a8d02fe40a8729045e02fc0a087f0a4c3188c0ed525f99ce094c69c522780ae489a92ec00d019d496e33482530d8549660d881ad00aa033a92bc5f907fa1e7a92acff924a7) (ReplayFast.packedGroup 6 0x8ae116822b0ff50a3e13a828e86ff0bcc1bf530189ba46c297fc62d02d207aa97ec6b50f054bee40089268fef1fdc03452f98bb617342ba52d7a5ae38441298e26a5bb1a9c96e52f79eb61122979c5f325e54bd62f983ef25e703f40de52f1849a384211dc23b05b537f60ad8dfca5df3f147e386af026d4bb62168456a5d7004c11e52e987fa3d22973c71b1e214b4604192d0a5cb079c0298f28a5c7101409280ad038d4b86487891d09d14b7e80f86cf25bb1aa43e847bb86921eea059c6070165424e35b9092a5b71aa43c152b38c3a109c274814525654b6612a824f1bfd4b5e127825b1c314b561278cf2a1a31aa486852d386420f9a3ddc41d069e0acc3dd425784ae37fa968c8011f754b3e24986c4a59b3c7c888523da47a246a1bfc16906fd4b2e09d835ca4c7181c93152c98c463fea963c00d04794b1620a839108910f2615e83c906b13ea6317843b1f514b0e1f8879ca5831df43e843c38786111295fc5e10dd14af60918340a4431014910833a89b70e9c26d52bb8e3e3f8295cc75924dd4ade1ec82ae8ff3187c3fc52b5806a15d2085d2591251041e0ae84870b41000e0858003020d4ace78f81d88d8f1ef436381d8a557106c95552b19ed23eea957c13906fd36ee2e38dbaa55b1e5c13d83e6a557243c48d90bd24b13d360aa8f4ca553053c6c752a79e460762950c86d10b608a41c792a0a54b151c84252a392221e7a066c5f907fa4a8c0de40cb819a032a951cf691e793bce779885710594a861ad83c90579090602c8240a53f18bc79c529d8eba0cfa94dc85b104d4a667ad844aa4e3180c93852979e46112a94ad29108954a4e1a0914f0af1416e203905aa5233c8c0ed50c5a42a079a7d4cfa900aa4312874c65921d1032e0658018a51f043c00c528d83ce3d5c0b8528b85ee1d02944c33d067e00dc110528785ea006291ac60308ca48d42b94fbf9ff2108c7df525b860a0d0a3bdc77b24b51cf626584cd0505163e3c98fe10bc61ad439e858f0f0d4a1613e82daa26b44d41f3528380664582940cf5b077d49fe17b83e6a4fb197432c8786a4f748841a1484391e2210a93cd2531ff549de7918444a2f3101418d9178a4eb00d423e5273802e05c2938c4650a0d49be2328578a4db0c6c1f352698c5e10ec3e852638252073a92fc71f0cc9496e3ba8664a1af181c86b4f5d882a3d7292cc8030891491e30e81daa47f1c748d5523d9006112a91cc43307cd066e09c819a907b20f42e2514d8066453242ec40710b948de0a2861d03b148d62ec85068167101409480b3039d488e1cd83bea4430f7415747458e8a23820dbc5d9036d0276345809ca317097c8c5480d8f1e20328c1d1552305352e24a8d4a9a4312cc69049978952265a90ec69924b5486e0d5921aa4330fc490e4a9987f22a628fec045246d477e24f9234a3b7127c92340f7894e03da6dec5ff1b79465635c9194a32709848c951578096455a873c69321cd4756335923aa25f10d489744ed8a6213b28e7c1fb243116ce1fa85b28a2312cc28851af805647f28a9c681235d428612c90a0a08f01148e74027804e411a872c02f22a542b601690ac835303b487240e58352039240bc1a9102d44ce1fc91328f7b188c3de44e9884213a27ddc3fd1f7532960ff8ca4a36300bc8d844d584ca1352289c0510a2537962f88de4a187100c86150fb895243ea887c02d221d40c60ca9030928b102c4a2485d8c0e21726d2c5ff1b490aae01982aaa31b09a48c651a9885a3fba39dc40103950ab634482ac864b0c9439d4d0f8d16343a8a7c03b229d3ba63068ee8a27b017489e506f807641ba8c1c62f1f8e3f1479c86af0f0d45562169200a26717dc91051258bee44b491050e38c52192286dc5f708923d6c91050d7889a073403a81268f7b109c3de4d4587fa17e44148911037a351479e44e98c3613a285ec6231e4224740ec83510f7942de05390a2a10702a48f2506d82763c5a833c407039501c6038802502113f9630e813d03b13f767f287bc9f8b18bc21d87cc8b8b131c2f785c49f7717e40df4e938c160732748c7051fd93a3631087cd0f92104c3898b0103b5354621d906c8a070f2420a844506920af2156c033055a089227bc4f70a06178a6a5c0230cda240c34b866d20e6008c47488e71f16406423185a92481351e83381e69a73008433789028e7703a439d4d2f808a3a32690c66d104643ea667cf8b1f6a333a687c039224933f6017867b08c5339e09e813f14cd3386358872099ab1a1485b4cd185fe1c42665c34d1d1132e602980ce841b00bc33d820c995312ec91c4ca5835606b4495c1fd03ee24aa64ec1f11265265e0c58996991719ec86b4c758cda118262fc4b5189f13fc7dc430580660c12524c7a313a711543f3491f806e02fa43cc03b017d07a633e81e890a7015406c483f89362fea0f4ce9303d1207e06780d8902b1fb43d8480985c21fb2368c6b3059a1c5a2b4c56914ed1a86654825b196d18d66528259196d155e2ab8ce1049633422abc25304b2332a26dc15f03351356356924e860b1a241568220840312745fd41e98cfa1c2a0a1c67d235103e63578724817f0a9483240738286343c07c8cd50cf600bc05f849303d2201c7c584630aa6201480c8fb500e6348426090fb0d3a352c6a8867f0d521cdc3678763048e08020f4c0731a42)) (q (ReplayFast.packedGroup 6 0x4aa291fc27f247d1fe621287f8a7f717ec87152498cfe49228e7c3f5239d13be2f784ee9173108445c458b884e162a3b8c0530ee1450e02d91429653108459453ef87de4fba59ac41b082e105459a503d8b6a40f29fcc3fb0f394fde1fc81bea7eb20a49e54afb87f22bea9f9c21927614a8e1f892a2a7e3004c00680b4a7df4bdc0df5163821e458a9f6c68b08f94fae7b488d2a7d310647f24bc58b4a2f127cecf9d0c814f9e35c8664a7cb26fc9f1c5b5180549d62829274a7c308d42cd4ab985021ba2555cab9155216945554ab98b5e16ac55c527ba4f611da9efc6151fe54f761f78ff2a7b710243da53a3a746249a7eecfdd0c814f661eb83cd06794f5e08d81a09fe33fc41df53d585ee40029e9c4e51afd4f4630687b4a79f106c4064afb87fa2bea931c40724c50bd62a582f48ea70bdc3a95239835a48e286dc3f921b54f360c98952a7970fbc0df422d87e208b28b1c54f22c54f267dc84751fd61a2c1a053c78cfe1a0c19e53c58eda2f6a611cf23260d2d561f783ed13cd26be2d88b54931f26bc4c785ad17a126be2d885a51321269e4d789a70b5a308a4d7c5b10b4a26ba93dc03b24f54f0e53f85a5150944961fc9124a78330ec2d28c2ea77f102490687b4a77b0d3c55153bba52248926a3c6b721da351a10ac215007942a6052801885eb0bd4854516385ea458a387c6590e1d4ee653681fd1391271620c844a8edf1dbc4e283baa7530cb49d447538ea64002982d3050b5a16d45fb47498e9238029dbd26908763f5c0f353b58bd617b42f38a2aa51f2f3c57c913314293276018928e938b10d43e849479a1e0cf2495c92b193a24ac4a381fb138924ae0ff892a993b07d464e53b38d0e11d293ac68724e94ec608f803c95ff139457f529187de0fb41f889e89f3b3e740ec526d88324a42878c77b0fa13a96193926c9cfb1e4c17990f09cdf0664196819e9cd339bc73e82591cd139f612d8e6e9cd3094c7344e6f9cde09541258ea49cdf39f41278e6ea75f255c2da8aaea4f7101401a803924f54e3e9c793ad935a16944d253ab87ba0f441a15391a7222f6a5f9c5b10b6a2fca9d4cfb9065e15e29d3cf211ff54e9694383e6a74722c432053a18cc219643ae523d87e248f4961539f929616c453f4e9381523a4a9cec61708324e6e3208f9d03b54e664ca93978b622f529cad25303b50d6e20e835aa72717ac2f485e718154e462d28bd4a60b26b42d589988e6f0cfc39b929da60a4a729c7c5ad0b6230829c6c5ad17b549ce0099272929f1bc41fd894ea717181c4a25389a676441c91b5387802a003409a43598846069c1ac5321a2663d6c9834a3583e64c824daca3503da26d29c2c275057d4e0e8a78f7d20fa142a9c0c6051fee1ec2999c10326664cea1accf2110da1b640eb82b306b14dfe1768854a6fb41f442581c6a05740ac1f3537b8c1a04da3d0c41f0f414de6346875ea6ef1a241125375a0de08943448506a6e702b408c81c69117105444553718d1a19929b7c62b238d4db61768d9f883e367a9b5c6850ec902be3058119015d224644884e8a6d30fc41c48de51e8f3d1c80d5367828a414a9b2c62d21894d8e3a187aca6c318b4858535f939e3df43d74f7985da3de29aec3eb062d02be05781c8a5970fc43cf50218d6a40823d0c83710e21e8242ac27507e620623d0c2ed071a4b2a183c3f70f410a4642a8819060e0a42748c40d1d214a061cb92810b654d6e1c49276a6b310341f3488b8712222a9abc6890e0d3de61fa8f7926754d562de81bca6a71bec380877aa5df4bbc7c6535188e200f29a7c38d06b94bbe37d92ee95ab107456a534d87ea03ec99985b2a6971df48585321884e4c8218ac2ed0629042e20d810a8be31d1c2f880ff08b14d2699d8f691bc949661fe9258a68f0e5c97b85b2a4b32484494830f24b13de60818f78a68b04fc82950c98d3208ca484c49f0d4a242240dd0c910354d0e39b8782a58310d496053418d56199297fc43325fd4cfe7919236846f08dc7b2430f87fa0c3a16bc3e700f70b5c03d533d9f8e3f1422780f8a0a710843b6905309d1088e34182229e933e642ec8ffe861f20a44888f49061e3cf2445c88b119145f6081917c9117222c222533b87ea17cc08181bc9d7b17e40818ebca67310542245237883e48da99bc6590ebd4cd641481bca2a300ec8a85333905621ac1894d9f828a18741ae8d9f03b14bc633f875e9ef33de418b474d806645ba3a4d2f11c4d194e3a686530e914cc61f68290a4bf1c7492f532f8d661c82996c00d025d4a2620492890f694cae19f803706794ca6311842703b14c9e20487590c0a1ed285ec427217949862139260a64b0dbc93453238c06143c2ec857aa643112479192c8a63f1abc9428018a63b1054222531b8cc6197c3c353198a8e3e662328f988e131a1438453178d6e1e1a085c10b0f7d4c5631587d0a627367c1ac507786764c141104295a0ee0a52988c6890e1144163cb9104a61f151c986c60308ca15ca985c65f0e1149fe0b2816100310d5621086230f7a0d540ec517b8f2a49fa7e0c6031f8101ee03d917aa61318247f686f925dd4c1e1f6844aa0b71d6482d4561a60a158419d46c78c46109c790891d0d8d4c1619d868d067d4c0e02d8170a4730bcc91c5289867a1a2494451878c3e461a3fdc73d07cd08b620d87d70895) (q (ReplayFast.packedGroup 6 0x8442418c51191e12ac3368c61070623b4102842a98c3008c1238211090631446478c6108571e543c98cdd085633c2647c4ab0cda1a5436288e911ce3e2c39490f721f633ba628c4ab0cda091c3ca87910d1a314434a86c511d2239c4768f8b0e520e0c3b590f70aa61d9419c8c7f031201aa628c68d095619b43cb85df0f2a0f942ea85cd0f22323c33290210d221b1447488ed1f160e0c3b58c510aa60ce43b24c8f895619b43ca879119ba08144748f8b0ed6154c3ae4c5199e2323c02281892271242e3cb85df07ca17542e68d172042342a387d1190ed51416241890b0e1e091c2828c510cd219ac8f38d4c98a300740c989028e1f31442b88caa8a0b120c282819319411416a1787910cd219ac6318d4d054614143874ca1848e120c4858c51194212848578204994312840c98ca1003a3154151920f19de42bc4724ca18326328448182a50cd6483c6774c51848e314463f801f23ce3282628c1930942011ca17824718a2348c250801f190e435464786af0a2a3232628c1931cf6035c6284e7b8942011c691c4d700d132ae34787950f221d72650cce90326325e334890298a3007400f8c50862300ec1884c6f869e2eea485cc6f121632568f38d22921731bc241868f0f2e177c1f285d50b9a40848f38ce900120114259890a98df091c2418c6f11da0e0c25991cc98df50bc34886c098c312cc8fe4483848e120c67a8c6f19ee50bc3558cfb18c223b41c184b300d606446554c61a85e1aac67d86910d9212c467c8c5f18c131be637826b19f531be2418cf5285e1a4466c8045048e128464a8cf90d9223b41c1851718de03448cc8c56992b12843cb87910d4a48746508cfe8d4b01143c988e70e5208c415887271a02148406a8c6e890733642418cf704d633ec33684970d4a008c022824723a5120e3cb8795090633ec34193408907336410884831a0e1a8c12384ab201212ac011804523b1120e3ca87930857166435a87808423091c135842b19b233ec64b80450d3232546838e7b042233d480488ed0706060c89c421184d633ec73d8699008a091c3cb85df07ca17542e6868f204233dc10888e711da1ca480c8383201e120c09f806a842309ac67d8e7b048e1e543c891cb1a06423c1089378a3971a6489f508f8baa17343cb85df07ca1a3c8108cf7241e320400f924c9cf712ac2508cf519ee1ad4a174c95885633640228c9704d633ec12390a7109e1ca41c188e7192a12cc8ea8d03241e320400f91ca992b09ac2158cfb19b2091c64b90a70e52239c34c82a518c31b0467f457d803a19a4916445189ca1182215c26b048e11446308ce51936011435190f70302213c1c18c951a1a008c0348493285a23d417f8e7b05c647bc1128d3f0cb210ac2be4e7b801a00dc6448e7b211d32561358ce503020b8c83782ff11e9318622883df07b60dec6308c9506a22eea630d1e70d2a091c02290f7109e1ca41c188e70d82327c0c088f505fe318489c8d1098c3479c123906f0546468c63051e78f2e1e446504ccb8f2e1e4c6704ca1854a4c42228c26b07be0f6c1bd824708a21e5c2ef83e50baa17346508ce5192a33c402181810d6a4084a17868d19b633bca1891389943332c35a8d41194222840c0884f070612cc03551398956479a665c0450f2e1e543c9942f0cca199c34691392866332ca1a878a9997332c65054358f2a17543c985db0f06167aa19d1391936343469f818100460412a18c8071f1643ea89cc4b3215712a4686445184d60f7c1ed837b048e44e4a178451211b50b4426c4a10956342a228c451211a2134a18508d8f2a1e4c3c18ca0909b0d340c0884d11b6228468f484d8f2a1e4c426884f211a0e0c85580690afe008c3c58d16a8631e543c99430a273114413583df07b60dec12387930d2244e46728c9519ba33c42509433100a40647ec8482a8670604250806aa27309ac12394330d5e35046508d29094222840c09138a86709ac1ef83db06f61aec2ea85db0b3a50ca360c6690d814b6e24b8d18950f1e543c992da936b24ac4da8a86a8671e4c3c254318f0633c2028ccf700a2336266fccdf00a2346aa17c7970f2a1a3c332542d9a3e125c686542b8cda19ac68a4535a3ba14d48e84fe99fd2178aa14c401038d509e2ad86770e955096341826b054a087a37bc6db051a1bdaa11c32d20f9508612c82531bfd0d6620c83eb05da11141ac8886a83f106430b8ff2a0732224486c8291222243479e48e3804619cc231474d865e1d3243ac4051e964ab43924873869a0e7443988750e52238a43ac87510e623e439490388cab19543a5541d868e1ca4807528384d64a0a935c02124d5506e151914ea8330074032528385464a0a81dc6a5207540e63a5865500993a0e81c820e9c2338041258e109cf33a0c2ad8e78a82f3c640fe9298a7474e8c6fb54158bb2172c2b954138c4a356aa08c99f12c6022c49b540fa81e09541278e70a81f39fc1258ea69fbb18547ee540d8452387a996c6030ae5487e00a932ca23b100c3d74f278bf63c9a383d21f0e0e1e5c88e540ba5d2502688381d8a68b0bb49a24b7785e60e9c5bb54078712111a7bbc4391eed46ae37c91aaa80b1bfc3aa87b4a80702f4580540180aa48a295cc12325714ffe3ec8c3e9a73096469c51df8042477a57dc3ef15f54fa60f993e8a7fb100497652a98222) (ReplayFast.packedGroup 6 0x42b48a68d728cd3314467d80b30422494447e82cb0d1a31cc69f804105390db62ae866906da342c6658d1286db1af42ae80b306da1b0c2158d270b9a176c26088508d87157467b825b0ec90db633482110d8610ac6658d5906da33b434c8d2086db3e241b68d5f0d2a3482361c6691996340412d80b304221e5c3ca86c30d1a47ac3328c8d0d222082361c78b1ab119a6554874d0d261b845588f8b0e8a1b84334855d01662acc12d86c311ce23b439483831126345434688fd1216348c66d48938cd202cc22880b30046096c0c9889323fa44e4020932f04221a348f589969567084467a8d03112647ac64047458dc22aa43498ab11f161b6c108874521f633d23a2c6690f22096c56687430bb617342b9874495631a4c33480b321bd2aa63a68693156223a44738729155210ac7c586e10cd202cc1088ab3208e336c6778451221e315463f82a328452ace3708f8b08561a4c33480b317d6315c129804504660d1c5594c5799b631b422880d118a92fae3348d1518ee11440688c6295671a4c36d872b1f1619a455988e18e5e2382559cd1718f211440688c6495631b8433491ee8e9b1a4c37086690aba02cc6858ab1104602cc108845118b20a8c3a6907d1a4e0cb48878c8495631a4c33480b319ee096c80488e911da3e2c1c1845118b2034463880411966063c89c4aa9842217542ed86b91f120174891836d24cd265e47e8c7e8dc3157464a8c5120d21e5c3c98ce123ce34446a4869300461b8468880b311d632846a648eba16a3dd480646e1a3ce084401180b30f2e1e54847825319d21ae47c48fdb26e20d1c1b68c9f1a9a00242c386e08ecb0844563457d8f2e1e449ab4451805211422aecca10eca1a5c2ae8d6308fe02cc10887950b9a1e443c985db0ae650ac4cb8d150d8a239c475901910ee15f42af8c8309822ac434e924105fe0cb468b857f0b5233d4559839d0cb23d9a2bec5db0b9a15cc05982110af9265e3b2855d1a951d962ae8d6308fe02cc10885cd0bb6343465085731a7e156c2bec4c1155115766b1847f016608443ca8791098215f4686804717d61a348f592f919121d944cb818b0aba0cbc0ce87cb19f63504127823519c92fae6b1857d1a1a11fc26080b30b9a176c2b991d71a7d15f634b80b3042215f41298cdb2232479c6898d1121ce239c80c869d009e345c11a8c988afb096c34b8d6308fe130410887950f222fac2be868d23d60cbc97c87648afb479c34b857d1a4235322bec5db0b9a15cc6b1847f098215f462b8fd88afb358c23f84c12232176c2e685730166315c6ac90e711d23e2c2be8521265f318c0688c7698af02cc8eb4beba3ce423c5f58d211a052fae05982110bbe173434691eb229a4be4640850f18ae15742728bea800f06342c180070f954c460c291488e8b1d1455d51018f2234248808cfea5fb011c00f818900d12ace39487970f2a1e4c55986650d6e1abc66d8d130e36144a916c7950f261adc1b6878295632ac45548747153948761298aaea3df02cc35f4ca18d1a32828eac02300cd2a861be824f15414686672876907b60f7c67d913186fa093c9de51198f2e1e4c99750f7904615f286ac037234142ee29c87e4a15f1cbc3f9508f84b633fa834d1e71a753f661298cee9cf71e5c3ca86649ac71a0c10885cd0bb61b3c3548ca10ae639ec68b8d630ab6309a73dc5d508fe176c354859b0b0630ca691c24f21ed328610887950f2247ac6504caf8e362ffa650d2f90eb902ce05984931941317e3c887930fc902ce0598c5f109b127c68f40b398be124c1088d23109a453c8a88fb923ba14040598caf0246128462c8c8520d232ca691c4b10942346a657c4a118be12c424982110baa0f6c68d84ab1a16453c8a88fb923ba14e405980d505ca3ca44da8cb2995731bc7dc4ca184221b5262fc4a918a2124c10887970bbe0f942ea85cd0966343434791511f7223f48108ce51a8221e46378d3b18be19c46508d3e98df08442ef85cd10f2506c2864c5f896631442548d0d285e1ac469e85d50b9a1e5c2ef83e50d1e40846a088fd19ca1a44108849323ba454462f8d3b0db632846378d3e99430bfc10891eb065e322467d8c8f831623d2637c55305fe1cbc3a587f311ed318643c8d3098a31a0c28248fd8f2e1e549f348518ae6475a108c25d04210ab619c82ac842309a4108478ba26243ea395c7950f264bf232bc66d09561daa215c7950f2210aa241c80520323f6481d442b865e4de2109c52118e6145406a8d2c842309ac21584830422091c3cb87950f2623f439586650cce1a2434682131a7634fc32b85990f01195e67283db0f220f7c1be8d410d460d3c87b872f10a22f0457686ed0cad1cae135842b11fa50bc67282471a3e50b43c587950f261e043c1857f068e1caa47ec42b04d633940228483048e1e4c348878b0d6a1abc68f8d3d11fa1e141a38233109e0e0c6288c5d003a347c123849f00cd314669e8d1f01a2148463948fd8afe064c1c08521003a31cc0688c5c8f1710ac1358ce509060f6c1ef837d18de3502395c8fd207514163cb8795268110ae2828483048e10ac6a584a10d2e1cac25088ed070632bc0c7806a885714142418211048e10ac66d80450f1643dc39488e709661a64395c72b23ce34423c5cd0b0f2a1e4c68b890b0b321ad47eb86670f16124c85d442b848e)))) (q (q (ReplayFast.packedGroup 6 0x42a24a8c0a11ed924fe4ab8a9f072e2a9a496c93f12a207bc496445f8046117c033416d802205b263bc1a106c20662639c61707e610647f94c718ff23c7c7fc4c6f874e45aa636c3eb1b913196064920498c71fb44684c6187d60e5c2244c5f8c5a19a22c2c3ef0b09317621a87ce98b718bc62b4c599c3a397c15d8dae98af1f7c6214c5587f24bca628c24b04b23ae23e5c7cb1c1d313e2908dae9803092c0a04bf98fb24f3a5f5d27727d119a6064866896ef137c26e8d82956710649834ab1870e469a554ce3127a63922550c2df0d9d274e06490c6935b4fa47919224932f17b41f7941e92171f6c961490783ee507a47cc5310c8123c61d1845691c30e4c10482ed2699231e7fc84c7017a14c458048a9882e111216bc2fd05ad229e13a80bd1f7d228e0549262907b18840d38541107a4fa2449c40f039d21e621d920090a3182c8cb482387ee3d646f248219eb606f240ec3f125891f2e1258e1e8f174b64708476591ae24446f2474d906217123a2c41922491bd6312859c8de710b48f846b1886e4802352c5c708991a7624f84b309523b5233cc617083e3e72334c4371e5115762ae92e88b774fac8994585883611222bec4e31c6915767b492568a6b1d0c07980cc893b020c95892568933400c251882286cb0d9448344838cb2197c38544638cf200bc741942688a30104258806687cb010c1f2442b808e008481643e58042060412a806886db1d645bb433f83de07e449f42138ce61142108c2111bda161c72142118b0a160c6f841b58aea366c2bb405180a202ce723849d1c79014625684991c7d001e017846280070db400386f5000e10ac1098cf906da50bc05980031a5a314435486ad1a3634dc66f87648007001c215821319f20db4a1780b3042201448f58c87031a000c69986b10d661abc68d8cdf0f9634da001c42b000e084c67c821100a247ac643818d06da454417f80b3283621e462d8d3121ce23a440e8003036a32d2028c00708560db4a17821122a20bfc0598d350cd6014469987450856001c1b6942f0422454417f8d350cd61af447488f90e961cbc69b86b5098632aa109c00704220db48a8868f0b9a176c19790d50aee1572028c6b10d661abc68d8cdf0de634da003c00700a208441b69151067e0cbc8f5879507aa1e441ef86a52539001e028821106da454419f832f23d60bfca17868f01661e5c2ef83e50baa1734003821318a223f48108c8919ca323c6a042139a3e12ec334400780a208441b69151067e47ac17f942f0166001c8ee91d1097614046448c5d031a011c1098ce50d6e350434e88a9101e5062109cc89031a23d4109400780a208441b69151067e47aca1782ff0166154c24184bb1912001c109cd410d5e084c69e448380a214d41b6942f042202cc3c8879317f2300c5578c010faa317c6a186ad25a90146108836d22a20cfc19791eb285e02cc6408483031633ec62886a90d5a12ec3348d0700a247742a987ca890708441b69151067e0cbc34780b3090633dc47e84b5243a3362241c211067e47ac1b69151065e320400f818b0d1e02cc3cb8795008e120c683869d0f9622a44538553101e23b48e8851100d213fc66c908f2066439c680448384220cfc8f5836d22a20cbc640942f01661e4c241453584220db48a8833f065e47aca1780b30a6a154c29c8fb9097612d42be85bb190233fc67d8cf70316011c3e5878b1a0d16ee2a986310b761a960c9825b1e76255a2ddcc891a3e063400f80470f9616ec6a088c70d6e203c8fe8ce489071adc66c851104a6120a19fc21106da0cfc34790d50b9a176c2bb86a4867f0db419f86a5a3ba14dc8e8433f86da50bc348821122a20bfc05985530e9a12ec25a833f19f6340c67b866b008e1bcc68386b719b2094c35291ca8f171a4435786b71a02336487382530d490cfe1b6874d09760f54108915107be0cfc09188210f160db4a1786b7042233940c9824f12ad20861b6874d096a12ec108915107aa0f7c19f8123104217542ed859b1a3e35040c9858313592086108836d22a20f541ef833f02461e2e12d819312ad1d36108836d22a202cc7dc8c4f0f161d34410825b155d208668187910f2642ec880478b84220db46278553285e1a440598c510d4e1aa43c58cf719fe340468386db0d3a228c681867111c11e2e55686ad0d5219a4127804719e21d960c987ca8e9b0f541ef833f024633ec0c989988e8b439c63046f58aa61572379c72f21a641243a54483900a507424146e1a5f61fe2215c36d0a5a31bc2ea85cd0c8e10aa346d1a11a81194e86a8fde8abb31bc8e8442b9e2a30fa1b6c36d0dc2157405982110ca6342c68f86730d061a348f9842b190a349c88788950d9e1a4435386a91a4a34a436d90ae8d1b157410883db07be33dc34686a90d5a34a48988cdc8d1b1a0c73d466999ee0f6c1ef86a90d5a34a45508cdc8ca70db46288d0d0cd2194c67d824f19ca31441089251059631cc02088fd0d1a34fc67d80230166064c88546538dc231441b68ccb1a7a1b6c6868673042210ac69f90fb0ab6226444d88f111f61b0c6a1879b0de61bd432984e5050a0bfc83e8c5c8d871e443c989d28cd30db46288d0d0dc20844334842b1a7e34342e685db0ae6156c55d4669804619cc62880b3042233ec3348ce5008a47f414e88071a7e3e2c34691eb08a2) (ReplayFast.packedGroup 6 0x34061f792f725e933fe48e8cfb8c2a1efa67cc5eb2479224e306889299ef1c6c05e901499eb07c499d4cf38a761d82678c7f91e36406a5f6c5fd17d933bea108e190496381a676c2ed07123af2674c76d1b3d33960d38621098e46fa55bc819156d08161fa81f9268d000633782051d1223a4000914499bf0c2c7f3818d1f9133763f68f8c99b749b41df4cd985da4d3a66bc38926d9334e3bd856a99a31de45704ccf87123de2665c75922c926ce31889b3133d332620f8bc2996b494c0ec4c958026003464a4cb38c521e5a657c417264132ae560882684ff09fc8d54ca388322992650c41b082e2efc4e98b2e993f10dc06481e2993704e40eb4c999e463fe264ac6291e9a03140f245bf8b7e1f32648c0c109c1323e79492e521ad32262a781630b3d319e3bc87730cc92e7e1f88da708952d5e3ec8c6090430fbc410858495ff3c8478b4ae18c561f22562c82912224ba47a8879c95833c847fc4aaf8c4e17fc3e685bf0f9d2a76a018ff8950f18048864a35894a009a4d6c6270e4d125634b866d092a1afa4bfc023094a0114915407580ea00c427049098952473247ecf2911eb0f340e648a58682453c99148538bfe18a4207844d0ac6485c7f781e700ea13822dfc6af0b7e3e32426c0570915211e02091a280e34ba40388fba908307cc4d648258c4a3e923cbc5fd0a72192a3cac15102b631e23c0c6b3059a0d9411f46538f0e39f43c0458d806a49d423e84f98d161ed2279c6df2081090e2529300844f1a64022866f04aa00841138233048601a41c6916d0409090e3379060844f1a6433782550b1901462ec8fb923ba45440288f3b02460cbc7ef40518d1e014488982431f7213e42798e3d095e254c11380d9188a3852121c18b0326375c86a8e2280a33ee426684f309f2178401d91dd22a21a3c12190d50246045c7e1879500a2194c9e68e228f2b3ee427984f90f29090e2e991dd1f7213cc3b084f90bc2176401d915100063f7c1978f3b0f2e090c96b93af15891e5e028865302e6254a3cac05701b1194e0018e3f04b6094c7118e1510a6462a113c2271f72176401d91dd0d1e194c889824f1c4647cc15b8fde8ca74b5c15b86528cab19ac32a913e8ed700dc6f0475f84ba090a0e9c1d303711a6e010804300d11416282890e800f2fec25980068d1b200c231c38926710cee5c68ae10de22dfa003c33b000e1b543c887930f2d0f8e0c9890887bf0e4451a433b8006118c19d827107c62134346879507b61e4c1ef8fd70d6a0dec3c143e388c633ec19d800319a60954412433b97f60cec42690ab11fa33ec64d81810086000c669802104aa1a2c69f884122fd0cee0018cd3004233ec12a833b1fae23f46a0866717f612a4686868b0d0e446469f8d3b1a7a45fc397869b0db648ca19dc00319a6008467d82550f22347c023884d108e05dc03488071f163ed48bf8d3f0676343433d83e30ed50cee001879507aa1e441ef91c30d160cec3af4847909a211c0018cd319f60f541ef88a523860cf469f830d032625fa452c00319a633ec1ea83df0676492c6444847a11a2fea013c027205246623cbc2e70fcd1cae023849f11491b0e022926a8b2b12cc5574505923a1fe2253c8551111118e361800687c7083c2a98cd086fb2d5c38d8c3686af32bc5a2400786ae350c2ca83571a86001c1be85d50bb60f8c54384a706de16721f1c0070baa176c2cd846307c62b02253c7950f261aa43c04463800e34ac2408aad07c70d5c6a1826f06f90d5e0038d2b0942000c66b83570cde41cc25080470006335c01091d886af000c12c8cd6800f2bfc2318d690baa0f6c1ef85db0a0a34640038ca30b3e161c89e8cf3070a0d5c2548b9e800f14142318d69000e46b46a140078006335c68c867b005e0df43ca87910d2a129c4758e8f201a359464888e90662039c0ca8f8b199e001c018855326d60f8a282c5050d56350c25984630a0a1ae4355879719e514162318d690006335c2ea85db0a0a350c337872b2476239c39488471946167c853913d19e5211e23185050e560df43cb8fdb19e51e5e0018cd71ad2350c337923b004223b41c1804500d20644664472b8a0a12cc6a145058f2e1e54340866488c72fec2318d430d6a1e5c3ca86650d0212a468c44639fae328c1be800319ae008412c8043030612cc03488050e5248b43958cf3068e43221bec37d0346350a1becd090006335c12a83d507be064c1be8d690a0a359419e830d0e5e2de447a8463093e33cc68c8d2b0d0223f2282c37d1ad234240c9800319ae095401087970f2a19fc33285050d5a34ac9178cf286fb2a1c4238d4306fa2a7469588fd0006335c684802104aa0d1c63382ef1aca1a2c68c8c8d89562fea633c1931a11211e1be8a9d1a5623f4684800319ae0954010867f0d02359468c917f108e3edc87d4a9d86fa1e5c3ca8c671a861ab433282651539319e0018cd71a1234e40c78cc886fb0d1c684800319ae09541ed83df19e60df41bd8fd71a56403c633884e953b34240018cd704aa0f541ef867f0d024f1c6b292db061a2a72633c38323bd2bfe123800319ae096436a8d4287c734646ab800319ae0f8c2ef83d50b9a319c157850f051a2bfa075c0eb1eae0f342264c87a53206fa4d6c397135932162a38572990710bc98a4c8187ba0f4419d4c7f8f221e4c3f34c798132)) (q (ReplayFast.packedGroup 6 0x124c18886c31c190dde073803908ca140427e8901200d0c4611384bb0085097e13490d4844f094c04f84931c56089c706825f0926473212fc699013e124c021880507061ca447688a1227e37c473180e71a1e483c4178310813b017404e40cb84be4352027c04300723304027825b04b238ac6a18e0c809f0274721804f1cbe3d0412e90a11c19013e04e8e430d2e027c2498043007233041bb8e2b04c6350c70680cb1be2060c02790230d35032e021803901ce40c41b5823d0196313a1bbc043032634e4706868f04ba453448f8d870012007464b409d813e124c66084b51c9a027472f86930ebe383412c802121ea23b41c184511b5e0b2c9288263239a38aa177c0751b0d027604e82471e81027604e85111c55027604f8493008633040c9875f059a38347ca866f00420d1c1778e630da2002414586c91b0e23a44768fb50706083c1f282ff1be2039c04e409f808600e48e18e630cd61bdc3c08377013e3834010917f1f6a23a432a8db700121b0472f84b320e6390c02e8e048cab027c70687810086470c73186f7004245fc7da88e9108a23ec18685530966195204fc3770086470c73187810dee19ac01c91dd1f72154c7d38e430966064c34b9149120626646f8801d0222048c02c8d870032027c837437789661e0402191c31c3a1a6473186f706ee44fa3c0c0431c561e0470684bb84d212ea3c0ce2b0f121e041318e1c8f0312cc3c047898dee16523c0c0450d32008437b804323861f1c73146f78086091c12d8e2b0976138e12c8e0c89771a3c86a430b8d2e194472142b78f02138a067c0d71b0d010e0678e551bba3304259830b1c8612ec71586510086383401d82b70ebe398c70e866b04a6446a021c0cf1caa0c2c72184bb1c5619442598ddd0cde0964021911b1c39010e0678e5504b219bc1858e43097638ac3288ddd0966007c85f8df10086474a328c6990d26387472f805d0a23098c7a044bb8616390c0678e550966377412d84bb1c1a089c4618cdf1c3a1a4c1a38e5f059a3e5225dc0cf1caa096c1858e4309663774660875f1c3a135c288430b9bba033c72a84b3061638ac12d84d725f90c2e0678e550d2e37740c584b3003e33041858e0d00760adc731866b0abe240c8a582531be2387402c8d428617062c69c420b8a2e36ba0efcfa71c39051e7d38e42819f033c6d78ddd0082007c0c5814703be091c137826b04ca38ac706830b00c6393425780650a2e201c7218fb5096e083c33a878901b1018e70e8daf008247046c38063100e20147da87290416083c7fe82850ca20024118924318b1077e6d7868103be12ec55a91131cbe148472141df9b5e393428b8dc8828f37740678daf001a051c6f8805b1c86077c0a185158d0212ec55a84e38a42397a0efc49f0082091c137826b2256145c7158e0d100e39347da91c1195246bc6c3828d0011051e6ee818b003e033c6d78041027206640ef824704de099471581471c39077e0288e0d03be387402f824b0d5612dc4a99153095e39320efcdaf0d5a01748a98e430287145c7264051801a4a0c028805f0d5a454c06c4051a50602fc23f86ab096e46248a991dd00a23f42067cddd019e014c02b80551be2390c70e8179003e291c24f86f7204640ea067ccc51982050c7068fbd1c8635cc70e803b1bba007c0c5849f04d602fc9419161044600246c3828505420a5c37b8807100a204480c903b0422375c726851509c6397c04882d300de033c0ef93a49baf09ac25d86d48def011403241438286311470e41438496384472184b7091e0cd48c28e5f1c9a03446c386f70012050c1378e2b095e375a708cded01aa39326f6c24b0936034436185151b0e201c72f8fb505a643847fe80089bc3092c010805300ae37c49268e429baf00841258045032601a440290190afe40ec6e4cfbd1c851e263c48008948f014c02b821093a3103c9e848f58cfe19f43d6484383ca078c2e388f48e1f008c3874105804612a4082429d89520a721a8c011001a05c20a5c0dd06a205ec0a546f789c619d47fe88430ded270e55389d9125b07bc526433f925a27444e1833f148d27460f681f313a1360e3158d8290430e244104da787e24a5a0bec3ef03ee221c4448f2110523c5c0be81bc9b3f1074950484187d621023afc0030ebd1dae001876a9b370e349a24d8382be4d2a360c6930d8106de2e881b69ae7000c8e24d698006464a644c62d191135960fc92f4990b17ec642436d88120db227dc609280913ce27d84f285230fcc14847bb85761eea35bd2e52519140e35b931e87830f0428148b98c3622e22c5c1a70b15358e9d9927a9abf07dc9ce488b87d6222a6acc1f92501355e1fe917c9a9b000c8bc4d49884a461a0dbc5dd036d350e001918a9a8318bc9db4d3f80063a9269ec40d25dd09fe3158fe104fe319a69dc62b18af100c21785bf8fbe16fc62b4c91a19a32448634d3786d60b6a69acac111a92abe3ee8aae9a671e449ac4d31a5462222696c71b1cc134ae29d904c9a530bb49b34d278cf625fa692c41926b648da690c38905da4d7268fc6131fe5346e1f794169a33106c3ec93de9a2f189c3e74d1587de17dc0de4d1387fa1f6c0fe838f0891344644485bd2669343629c8bec9a1703cc99a458583de1612684c405055d341e41491ce8be30bb42f84d038c2e3fea485c5eb1215) (q (ReplayFast.packedGroup 6 0x1a640ef404d80423954123804c809f1e8c66a404d84b20c14706402d80420c2c72a40278cc61c2a010c01d1c7212a40168e2b0042387400e8e39004e01346ee804f23ee3832027c0450cf6092c0e9404d804e00b471580211c3a47cc706804d04de43e2026c01d1c72398c87d889f101e1b0a013c02d1c56008470e8045003a38e40138009009a01448f9867f1c1a398c125855b21f60414872889503060a343948df11b0e01d402740519cbe009c00486db003a38e433980211c3a1a7c0168e2b008a008c65f8cc3009a47cc706824b00a2398c2ad90fb020a439444a889f03061ca43f987fd046208cc399820f057221544378cd880a3008470e802d1c5601348f98e0d049609bc0138009003a38e4339804500a219843674051866209bc97887630aa615bc3878177077a11548bb404d8042387400e8e39004e00243398ddd03720114011818b2211009e0168e2b00423874022801d1c72008c013824b1c1a47cca128ddd065e062c7319109221d009e0168e2b00423874022801d1c72009c70691f31bba074c33b8e63065e5092013c0211c3a397c0138e4d01ae361c8ab804781aa36ba013c0211c3a011400e8e390046009c8b98d87008703446d7402d8042387400e8e39004600b4021884f070647f2016c02d1c1a007471c8493092e07547214043804238741278045003a38e401191a5005a383400e8e390046010c72180471be2016c7d890fb1c9a398c02686730012509419c8ddd117a4a0c26f8d86809b007471c8461215a137426f8ddd00120ab46c34047805a38340108e1d049e011400e8e39069a0134117869f0562397c870800904264a0c6c34043804238741278045003a38e4011902500423874127900f06920d1c28982b111b637c40168e0d207615fc021800921c2397c62c871b0e4649a41358aca8087011400e8e39004619cc47184610086201c8fe40438c3237c400e8e39197e330c22e90ad1bba014401b87f500de02ec2708dae805b008470e824f008a007471c8023197e330c33d802d0086201c4028f8b1f6a1ca480c91b119fa0834107917f0bde0a141808309008e393403291851c86144c807903b04ea0d2c2a08619098e233a032ce630cfe0a1400e8e392362134c3948021009e01b400480638426033a028c54301ca1712027ce1d1cbe31648cd4047803a38e48d884d3004238740228023004e090c6c38009222a034472f91731b5d010e0108e1d008a007471c802d049e4752016c01d095238e2010c265008e007471c80211bba00b43568c451b5e010402788071f163ed40218e2b00a246cc706405184aa322a027d19100c9011e0108ddd031205e47158fd51be1008601080630d5a007471c804f0972390c10880471faa09047158051053a3f4c731404f803a38e4031857f227a390c24b86ad249e002466082111faa01641208e2b0ed6013c02881931c1a36bc14582ee80c7018c00e8e391faa37c4021889b118a492473184a90306156c2db4043803a38e492490fb1cc50086726802128024944021402180423934166851b1cbd018e03186d4809f013c0a340639c56330424980631c8612e402e92510ed601447068c45003a38e40e28e630cf6064c7268daf008224240a0870f100e202c14285531f162314121800920be399c31c85b880c738ac356847f00c650049148241047e36bc6f891fb0302067c2d08973017a2522031cc45009e36ba028ccc1198a0954706803722c2088c16483211e95013e29082cd1cbd010e1058e42804331146d7401d809e39540288df1003a390c02d8fbc803b010c0278e55004238348f98e2b198200e40288df11ad23874127804501ce064c0798cbf198a330c24f80631b5e014c03a84e11b0e01bc03e801d00d61fdc1f18381100e20142bf858110221ca4807834706960d240ba881703c215b48e884d3011e02441fc82750795018e0108e0d009e39542908e5f0d4e09ac04f40518086013c72a80211c1a47cc7158cc10272018c72188f31c3a1dac130805500a1018e021804f1caa008470691f30272067c71581930d0200e425b8fbd230246248e1847b002a38747318553049e21cc17f906f105e04b2010c04f1caa027472184b7230238748d68df1030600846f08fae8043010c0278e55013a390c8c08e1d049612dc8e18e630d5600840348e4d22a6018c137830d1c5501a6021804f1caa027472191811c3a011412584b72386398c01084af00d2201c7da911322fe09bc715409d809e395404e82470496387462286ad1b5e027e8a98142813b013c72a809d1c3a31146d785171c9a099428a409d8086013c72a849f0072027472691c11952361c0048675051a10aa04ec04f1caa145c6f68dae809f010c04f8493044e387404e8e430d2e097c6878e63009e383412c8d3911ca064c0c188e71c5637c480c805906d64914396404f8086097c04f82271c3a0274721869709261a3c02780cb23a201647158553262237c212fc2271c3a0274721825f1c9a145c6d78055009d097e04f84930086140427f8d870012097c7068259051605dc0c183771be1097e27e8501013e119c23282271c3a010c01c804f0196005402c819f120204ba113c09f07ca119c11380430622097c706431186220e0c47682530d32027c24990f487cb0c441c188ed04a6027c24980431a1e472c7314311813e) (ReplayFast.packedGroup 6 0x30da3fbcf1b0ff101be0378aa88feb03f4a0547f3830637ca3e3d1e91fd63d0a3d5c61304390f0e20b8b5a85830f0c1604653a2f6194a3d0c39124f10d2e1a5879c8f1308a4756478188761e440d6840318b61f7c8c1807b21823f123bad171047a016484f476ba22e0f9a2dfc71b0b7d13b644284ec88a71c6c2988452811f1bc4047475f8c2a14c42638ff9017a1c6c58047418f423fea396c41b07da3c743fc470f8a621c6c5fc46f78832308c34b4355884e1e3c0d38f21123a0d5436c43c990da216c20a822907911b6e23492068d93180c63c84712131015e35a80568d8b02dc90146c38d321992360c6051fee1eb202bc4911fc6015c6a846bfa6c6333a35cc6050f621eb41e786ff0df21dec669900124bd1a9e232853709891a961f781ef028a187465a469b886a1dd43e846998a9a4a2a34bc1ef1ff11a4e36f8f8c8cef151c317859e839f102c05381ce8ceb14dc7a441eb8c5a48540f546739a623182337cf551a4119ae35486558caa1b3a331c9511ee5195633f867d13a119462328537282a142231cc43b1921072e0e591e5079e0f3405080950a85073642880a90c1602bc08681cc8b8b046c8b190a312a20f6e0ae819880f318b42a386070356079479488fd242a0f6c03c44bb89761efa2dfc275030116362058c40889b18b429081e50b1a23f20eac1592402480c1eb83cd0b7e075422680a10b9203c429045bf8232043429045b9a42a4d8203ac62d0de610b47b991b500ea079a2dbc60d0a8e1d6409485768b1b025490a437f88761df41bf45879e8e234a2bec54f02c6044c84e456f82a2056c4a84543a55214847a681e289ff148442141cd839a0f3429081e311fa055427f8f4c8a43031474545159e9a433a289c3c10866181c0f18f2902c2174c4a8809f0a010f0606291fa86bb0f041ae44998932431a288c60518ad1406093903e89ff174c04f4499818a126227ec401085a323a271c40f0c1a163444980391a1e11f434389d089c31f6422444d7a19e3dcc8da8075218d132629c904c8977146c93044b98996199225ad2dd0d99127686383351a811266060812710a1125631290b088c33e6c00c84710ae9077e05781de88bb161c3de44518912122c32c800d08f110ae23c8c84868b167435a834486e31edc1a3837087cb0fbc1cb912d0b650f8e21c8aae8797422432683c78bfe1f9a1c0c39106ef07e4680437584de13121b8c7850eda00721a6c2f3074e44ba145c46505161d0c91a94150dd612747ff434b8e861e7c3759234869320d44148d64864f0fc4912431b8c02191a188c5fd1f410c3607981a086170e1c0d04309886a2aba182c52d0c990c061ff903685df10e41e783d1070a1f0c16d42b797be0adc15cc7db0fb2313215bcbdf05530aa45f342ad8e864fe2155d3270eb2496a154c7d517d10a7620d878f04ea0fb455b428b8c06033479e80f312324b4484c426187e23d74961425f84be0e341c88b7284bf26041c4899484872fdc2d78c20846717fc3da409f92a243bc040406f80de027a117c10d12a1089e314927f03cd082e27f93b2805f00bc105422382ae48140cb80c1018a3e6a110c3c70512321a075c1ab01d6178a10ec4171fe5084e21784030c1216fa108c27d0101083e20581cc841b0f5c7b1420b99fa19ec8ac41e1879e1eac3a041df8bfa191c2e99083015236e468641d5838e07241e685c703cd074e38d88a6838b11147918ffa83730fac68c4181884a3cba0a3c6012111050e74a825904963ad2082c4090ec503de21287f90e363cc2072c4071d25033e64c8fcc81973fec7918f1281770fac692409f96ee35ea04ec3952249023e0458ef3226501be5548b770af901b66288e7704a63a6a034c4051cf9019621c8d1680c717ac3ed8b9e80ab173c1f34051a29e011e01b857880873e6c7d1402d9f124f82011cd970b2e1f22010c37506e20f9a00ec0211caa007471c84ab0042007401684c50046390c02180648047007471c80430042395401186511c56064c06a8daf0082135c89c4023808e008472a8043003a38e401188eb1cc619b402886570aa6418402180211caa007471c804101ee377478391391b0e05dc0c98183006238ac6da8df080a3010c0108e55003a402c71c404d8d4a079a021c0430012013470e8247004239546608cc504b6096471580511c19013601082531ca9010e0108e550086094c70e404380423954271804d048e007471c80211caa19b466080431e82397c3498d43006643dc6c3404d8042395412d8e2a8087091c0108e5519823314009800d00aa01746d78e4304b638ac8c68043052e0ada021d18d043a088418d86590cb63e0c11f828306c900b600e8e39004239543368cc1198a010c123825b04a609647158e1d1c1a00b40268e4d00a2002435f88e91f16018a028c689054a02fc10f800f001a0c9c18d82a91f06197c1418365047901360288e430042395412d8e2b005a007471c80230cda126424a8d8711d201347c59013001101460108e5504b638ac01682591c1a094c70e8247003a38e43368cc1198a465415584991b0d010e028801d1c72008c0108e5511da0e0c0348d8700da3934228804280db033c034c01d1c72008c476838300ca390c7838daf068a1ae42648e1c80cb007471c80211a963952028c01d1c72008472a866d20e61b1472180211caa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x113446e880311ae20a426b8be11176247c242825f12b60fbc2d993391641256e4f7846313d912162f4861311f2235c4148631090a27e46b28b52923f09dc5f084d70c2617a447c88dd10062354459844d11e622ea242c605090a34f2479cc451e26283245dc97710cb311449c4115835a18c408a46e390ca22ea293c7f917d111660518097191d113631692c125fe1c4c293416788121d5c3d74079a41618b42be844d02ce01e406280c121ae14041e680a12189059e2be920b0c5a1b8c05b8f2903ca0f341ec816302ce254447981c7242a00dc22c89010ff2248448888d325961bac157895d0712256a22cc3f10b0e406c3fb84588dc71b8c22989008dc7161c2298459931a26144d489690e8e0bb420580a71e121162226c98b130627041c483eb19e10e361f6901a84ef11340fb81ff129611340ff81f70dc6247c318920b01d615f413b825f076e1fa47658981071a26f24c0c62d0a8e01e490d80c501a614021c6c7111da20e344c04277889a07fc37180eb241607dc48f8ca50c6215f412f89bd022a26844b2858712ed045686781630c5a10ec2be920b08161fbc13b40eb8c62135c08a80ea923f1f643ed89bf1296135c4de46e3889a181e0ff81fd1271161e1f8858680f3181c3168079014223f22bec62d0afa1b8c05080950a4248540f246e38c5a15f409284ff242a14844794527816e149a226c44d241613ce4ca81f514d91136318844d0fde11344ca81f503f629b43188a1509ae0452226c995089a07d40fd8a6d17d218b40d687931f8e3f1486390cf00fa164c2f18a150c0e4e62092c407024a071a226c99503f607d45e787b70c622854536811501d60adc226892112224e645f3938b11a62be2226c615123e2752075c62d0f223b943068f73242e13cc075844c822b18b40d587e920b218342078f73236a485c2268113022a03ac2a784f30dc533169838b1c9573184c42248f39e520f6447988fc9127133c55c478b848e1e2a019c225006e00cc4494b75a52233145ba467782d21df433b41eba2e207aa66ac45519a923c621488f083d74bfc97581ea8f9f180c237857484ef1f3413b87ce9aa32d746a5c71b1891350e2da8b468f071e0c2d045278c26149a6a0c195007a02b207cc72701f247b269ccf8d0f5e18149044d318bba0f9a3d3c7a70df6413a692c9570b622af2690c62b25811b5e26184bd0d02407a32ec65d0dad07ae97f92c703d51e0e2a687829a2f1ad49a14d0d84f20202680cff523861ed267ec5eb0bda28f2374c60511421ed43748ff699bf43b42ce405f890e017a3a4c6cb08f9156e49b85b1144d095e56587d5159109461288255049e39d42ad8e6a84a339e41258eab0ab63a8a124c7490492094412b42499c0e092470c4cd9a35a166a66ace471c4a094470b4ccf8cb2447a486c90d1069332e712824f1c2d21260d78848934717ac2f489a28137006404d8080969b17ac2f48b4c998b0fdc1fa8a16860f3cac1834cc3898e02f474642b997c21f6c62342a985720aa2660c0bd17bd32fe3028cca995310147a944858a8e1fbc3f68759264e181431586fb0e0215cc2bb8c6711be166c34c84848d531ad435484c2992f11d43458d62822f045c7cc475b8eb623ea648c5470b36016c8584a69883610545344c8fa42a433a645c609277d287650e85af14511a4e92f827e826f1a4c09b4535a61e14d498c48e391c62a3a643c5eb0bda285a641c59f0b36057470240b188e202c42854c6f8c2a4e8a1a2c1590c5a0d148434c5b8bda17a4511489591ae2374401889498b311ac2604c5798ae125c2558e3e98af38bc2508e3298a300e40cc4c4f807204d2622c3ef04393106340847c85fb3c5432042778ee61e4c13b82fd255a319a13bc6590cba196c17e827697bf185c9cd46e3a3c2274203ec6e300fa134212fcbdf04be2e6a611c27123a213025fbc65b0f9a03e43e74bdf84be26241cb8b6897272cc45b1881d12ed2d6e5e0839113792ca65b98be70e8e2f52580c41b11aa237485e880309c12ade2968640955f17248b4470385e60e1237ec7030dfa1992554c41b16ad291e1918d329467000c96949d58f7e25ce38d8b3e92a747d425584a11da5252620d891f884a2ca2480c901131a0e244c2490987e22e4a480c391072e2daa47fd15122de15ca47dc46f26591216242866491e7172c04048eb84f60aba2a7c0170a9e413a467c15f18dd118e1f58462815b0574467409b813602b2474c9bf11cf16c461748e58bd23072397c91d0f7a242c96583270e5e19c485e88fe84c30e243a382608b2f365c2cb8c8291c729fc46dc74714c5233e0a98018918b121c25e45f18a0a3792221d1c900310e363a389a482670e342f84027864a110c4e8865d004d005600a800d0265230e38988a686bb08e47b242c1882e04ec1ae81d710723c843b48861110e0b043e448bd87de321a056c0ad0031228638086fb0cc91a3646e83eb0d19226e61b86d3176922561f8830f24491cfe1b9873f262d01360a7810d0099221698d80f890e7197482543c388360f0a437c4690a1521b62059372908b17ac3208f8511a520de50589ff07162752419c8331ff11e2e3c5883725ad210e4fa8a0b0452275241bc68325bd0b0638982c086bb10641c8813b03ae20e441b8f2110c221c4443835c902f106c20a8bb890231fe451947fd8ff2) (ReplayFast.packedGroup 6 0x25942d88b0a8a233e1c37140318062002c172870d05ce1d2c2888a89085a18b4379920b0182079c06a80d1242a393c037876308d634923a5c74b0bd2185c32088d7122200c40058b6311a60b9456b474b8c2e17a469a86408b2f29cc2da894a8a231444018800b0c621f943a587df0daa4ebc4228597103921162a3862b0efa34846488e050b351b9e37384d08d671acc120481d8a7a33523efc2e700151446318853d1c9d00c601885110bd214c43ef93e5084a1c6c40647df9a8626da3d5ccdf0b3500c629880310bd21eaa018c0310e5e002a373c6e707cd1eee4fb871b147500c628885e900621eae309864111aa3c845448ff916b91b7e30986e28063002c3938791035a10b43168e4b0de6079c06092150f5618142a3846b0bc6484426886df006201ba3d5c8e90e362d723b1c24722e21154665474b97e640f44cc4511801618ac3ef842f0f9a1dcc69d85cf18861abc28884030f2203e438b865b0dca44743b1873587ce0c7c86147318b62309a397c0d50de51c6601c8d008137410c04d4453884a114a1e4c38f07911c3e2f4870e8def07bc37b46a5883e1a92328c6030ca10f960fc83e48557102415540cb83e6032a38ac7db19f11bbe1258d2682fb17b40be46e38bd223e20b9c19102e50cce1998a32860310a418042278866089a1b8c57f06e1176e0ff8aa88b6f0ae461f45b3883229a20dbc5db036d16860fb8c7286b30e241ac45598f1e1eea2a2c419196909361fe9038829b10546894001849a0002015c02b0299146e0f8899689c3103c9bd4485816e0602226c4170836106452e42c1882e106452b42a9882a3282005cf15001509de15f851b0579052e204920d0f6101e62988bcc80172d74005807904ee2f840a582a902961f6c4de8a8f0fa63f2c31587db17822d6c05e82c082971f643e9814b1522105c3ec87d3137e11344688b91072e0fac22ccc99088911363ec88e8843b0e5c1f5844482972a244db814b11a2185c7e5862b182a2eec5c587410ed2330a0a5ca89136e3f2c31585b1176202f41c882c0801709dc2428459043a002c2bf8079169a052c2268b4b0c2e13845b1884515ad138630b864111ba200c5b1832707360b8c54d444d969a295452e8a5b083618541f88641108a2374527880309c20e6c1718a42829725e44bd89410c2a2fe432088d511ae237448888030e5d021e1cb83eb0215002e22c800b0bd22d2a005c087043a113420c861708b209dc32088dd10063184592800b0b6e021c22c85b116a5021e22c89768017116400585ed0bd227ca005c57f04ee116410e844d083212145b2800b0c2e190446a88d711ba3c84414880303b205ec4fc400b8832185c4b789310bd231bc3208d5f11aa235c46e8f211052200c0ec8f192796161406e804902960094043800a82f70fbc78c817b24491166242807904ee11644728c710bd229e222cc21d08b21132242cc15090a09dc10e844d0c2e17a4320854511aa3c84836862b16624b043be87130832185c2f4864111aa3c840ec81391166131c291847f0b4115164bb8485843a11342f48459817a357a226c07914f201e42268a5880c7105c031444d8bd2087403c8277089a105c52983ed1a3d113610e807904ee184c2f4864111ba200c4a5922305c62932130c27904f6134210ecb3f179e09dc03c85e90c26190446a8f211ff229b208ac4231981011e7dc804681d703f468d40e1a26616cc56e407997c201e43ed80eb188d01e603c8b4b00f203ac5f082770c26306c2f583f1043901e60758be104ee038408a826100f211642f4861311f223744018b6307e2211440e8adb15a2106c6378b5709c210cc0b4876915622b3a03cc41700f1098608a827717c203ac13084590bd2184c47c88d511ba22cc401844d090a2114479448595b22ccc1f692c488b3256455c897884c3045413b8be101d609842f4861310ca23e41f883ed11aa23744598803089a3c4c57740638de2018a130c5e90c2623e446e880311763f344b3411584ee2f8407580e10bd24e2c2be920b022a2cd403c826108b2223c45886410c2a26ba22ccc6116422074593426192f225c44b5826112d901e6905857d0bd201e42f486130e1e23e448088dd10063184484844881c311642bf848501c217a430988f911ba200c2a289fb13fa1eac1f8841b18de2d5c270843302d21da455889ec8a8b17a430988f911ae244441488d5098e15fc0d28f191aca16cc07a8b630f1a4b2c961887f0dde1cc42a288f70e9503862f4893112f625e40d28613098e1e3c5fc8c6f11f21c5438c88d511ae21fc41489110e6a3c6496592c301c21bbc2ac86e291e720745684865882e17a468f44598bd2184c47c88d51166113446e880308b22e4a3d5c9fb103a27ba22cc5e90c2623e446a88b3089a237440188f30bd2184c43240eb97c203ac22c87d9189103ae07587aa9177105c98347ab97c209dc45d8b4b14460fbc2f687aa917711645f082770bd2184c47c88d7105218c43f6848512ea27dc6b285b316a6234459244858bd2184c6228a3688b3305426b8be104ee12143e9845916ba3f2c20b89b7146e1ebe5dd8b170722449222ccfc50ee61de47e3843b035a103422c8d3d11421ebc07c86050dca47849568323055d12162f482770c2623e446b882909ae121448f89f922662b5a242c5e904ee184c47c88d51166)) (q (ReplayFast.packedGroup 6 0xc4c37c86ff0d26319c3a88698862718249ed923f19161d5c38f827e852303cc7c9428d8eaa23ea143c3af032d06ee4348829037a06ec18983170b820a34143829093db04e4446c62103b11dee37c86ff0ef5183613a88bb111a4cc20e2c621038900ce207860d1e0a00ca4f0c1390c4215121a2c345240502760f7809c86b721c41ad48b98e3622e24eec0c1021e065a111c3ab044525664ac8ff88e6f0e9c39b44859e72481430784848137029c29084ff02aa026a4eac119039127362b781969123106c44849af9e72481430789a1816e47fa380c7ed0e0122f62fb88bc93331c9c696496d87de25b24cbc7ef1309263638b87d09317035c0a449858c5e10ec99e4737a0ce0bcc7a2811b080e1cdc84046b3886a3f3c8d386b30fa122a60f788a8930702dc64d8198821f043c08f801892f718347a28ecf0e033b945228ee88b134b7438086ce8a571624295467b8cf6451a397c6230e5d25e697088d292ef18648f1474d816a0362397c71b0e5d15060d28d530a821d324b8cd9f110e105c4b8497587fa2b124b8c38f088925be1768ce892db4cec1ca912c92d732ac89948a9a266209c7908696894f105c1c482ed094e22a214ec38905da0a724b4c2f306851a961c486a492cf47441574701881a1c0433f87b492bb12a476e46ab898a1aac25e494d8e263342484c95d04522532038c0dd00e1102e484828280fb1adc03e840b09a1049686783c1218e05844a881250a41259630287592511256e40185da92b33c8c454c3ed1151250602081408ca7194c1ee8874927f16b4541493185c22d72289c2dd16b9097e12f83b71bd514061e085130182435c2808127079e02844a8927f1b1d24ae10482291bfd241e883928e85570fb4298890682530bcc094926320b60e94155491f8a2244ca484c07b0815240642e938e8b9b0a5c640440ba63649a208ac5310229083e13e80e0838f029c20592e3041e071c1e085cd0226410c91c48e5806243fa3d0c5ad006230ca39ad3c517351b8e27487f913dd1b1e90b905d2369149e2938b3e86ab16b4518422188361a341f892ab06aa088492b468d910e4c1a2c2c7ef1f9513f620c87a080633054005c0310c5a19a400544ed8d1a1b8a018c031136d13864b29133127106160c287db14810c9e4728c4885ab29443788a8a81c310c481b4031801618c439a80e100621f4c16a862b08724dbc3e685b70e3a1c7c27042d580621cd40bd403180622a220c6c0c3018e0062018c61703ea1b8c01881f50c2e23547908ffb11ba200c0c68ab312122bb20c6c735006207d430b88d51e423fec5cd40318062002c070832711aa3c8416e8f17027210c40d587350c6213b43c8840f09fa0bcc88283e7031a1fb43be8d2105aa1c0a27ec00b03ea0c9c20c82dd11ba200c630930715c513b60fa82dd11ba200c46b89110c621fbc7e584fd083208b466243278e6a2f820c6c60d1dca120c0a54185942e1f5450c417d87de06340be9225104e061457f418d9e320fbc0be818d2449038639a800b01c20b7454486170fa605ec7e5892b064e13b44134327925628dc8998b1682f718c4099cbe127fe3122070c73512120384544892b0c2e04cc37140e19512002c21889090e6a24ac30b83270efa348437188d511ae03847908829251e3c5c09c82cd0e05038646b88dd1052200c070928f0832318455989dc81c3237440188d71052235479085e901c205ec78b4327801610c44848735125618c43f6803111aa235c46e88291006247c179832711a20b7c2c2928f08320efc983839b139916164808585070e1b1a2c2d1331202161457b432791ae20a446a870d1cba0c9c1c386c7163644cc6aa432791ba200c4988d5513d20c9c4f0493191ba200c46b882915f644cc9128af6923f0b7c47b490985ba002a099c61711aa04cc7908a1520da2832480d13315fa359458748f7877a38b449f839920f51cd6170800a8dcb16c45c244fd989a234c58f44ed9e423fec5dd413391aa235c79088291ff644cc576403183ea185c371400b936e002c01881330c5623dc27e873083d71bc42764133921226da03ac41d22b500c609989a1006207ec00581eb02661b9403a8a228dcb00c40fd81eb0016482c0998631144615f43f286e527f91cbe05e818083d707ac09989a083d704cc01881f514f104ce0f58b6103d600c4005897503f607d44fb8a570c5a01d490584fd0afa1cd45af8b2f16a204cc59141eb936e002c47b8031121231249058075085a240431f87d50e5e2ef4173872703d62b2438d82291d65242601881f5151123de01888f7136d240637980b708a523de0fd8a368ebf239451f47358faa2d7a018c03116b9173e3788c4a806323dc3af803100161f4c7e585cf21861b9617383b88b9f18ac21787cd0ef234ec2e78c4308061e4407c87170dca1cd488e475f8ebe312247bc8f7182923e609c940a91ef1d7c01887d3001626dc624862b085e1f34621877911ee2a241728717162e311c3788f150b622a647248c27130228da47bc00b00621d7c624862b0fa6310c38988c691e70b9458b48c78c2e231a3afc75f182923963ea8c468ebf002c472875f151123963db872f1e2a1c9c38d8e4a90cb453c4258574908b10943c7937e82cf1bac0b3481d8dda08aa018c03118291f7e39387e51cc11d8e38d8533101900c629880308e97) (ReplayFast.packedGroup 6 0x229213dc7a103f617b413d8355084a1c6c4068be70b6a4e64296828b178d0d565f4827b83f618c413d871b0fbd09ee17381fb0c620ffc21687e508ae0e8c3ba8acb281a2efa13bc7d31d222c5a04dc58d128a21b408685cb013504960798198807f00fc5c541138f2618b40d68113264e13d47e0403f807e2d72075cfc51f8e1abc317843b0f2606b415f87730dfa03e4171865b04f6433c5688ca90b321b5c23d916681c714dc938403f882e00fc21d862f01c6135c0758879253e431c86792e51f5203040a7810f1e9a261430987d3024a371c1718219276209dc148cc5b1e2a061451b42778c1211c42348589143a07f413b4125887e06841d782e881eb3d7c3ac82e3024a10ec0b483bb01e9049638284d7219e2b4454d916681eb02ac3828f5f035a1732075c8e521fe10fc07184090456135c3178793035a28dc07a80eb136d03d620b8609184e1d6499385471a3613dc14840e3887e18c44cb88e501c6101421d8793087e06b431887ef0b6e3f1c7e286af0ca63f1c417862f08761e4c21f81ad02d20afc7d482e30776049407a8a0d13b20e443c44125887e0eec4c48957071e1e2207ac417184e0e045dd40e3887e18c43f78fc71f8a03d401880e3024a221207ac0e5146e10fc31885b701ca311c20b85eb03fa4a4407a861305e314b47f942bf9f82132c07c40e381c61e843ed89b881c71e840718936856f14dc14540eb882e03aa159c537018a148463c886e84ef33bc55540f581ea09dc0728355127109de07a857d127216c40898a2881eb03d49c781fd260a0a2c61c85ad137903d608981690c2603d20b4c43b25fe34841bf877d02d21c0c1d282d881eb0fbc0fe85ed082e1d2c13a88bb1a363fcc443885b04ee03d412681c78b6226f207ac8bb111220a49e580850112221c13a83ef034a105c61689a517621e3491e8b9f01ea1b6433887331039044e3178793035a3f0426684cb0a8e1d6c63385b91922322409586c8807f00fc0898c48830b07f49ee41138226353c51b843f0c6207f43f68e910e1e3052089c43f022605ec62491bb146e27740fe818515da0dc40f38b12830b07f43964113887e05ec08981850f4226ea0c2c185237228ea0c2c417087e18c44dd8c63057d044e21f863102261fb44688a370afa4e3a089c1fd0e5a2c5a071c1fd0366105c3d09411117a267a01fc43f0c620adc3ec81fd007e03c451b40a7945e1694513403f8fb207fc4dd87d903fa07fc0c2843f0c6224ec3f5892f006224dc0e3858d014e4b8c08984ff0a424c0c0b8803f00b203641f885eb0c2a1e3c0ff84170c621c9c29e84930ff21c6c49089291dee3b046d18dd11ac22444401851d28320acc40c887d1216111c2ac880501c61ccc178492f905e24e2408c6e310211f6621f86310fd6266462442bf9a3603f46154185887e27ac0ff81fd057e1f643ed818501e2270215fc1fd125e03c451f892f01e207f44f3827503fa24bc30a80f12522105c21f8631126a1fa451887f90e3624944948485030221844018a0d0f0a0afc80d876d1ace156249ac9a1240524be0fe81ff125e24f42be885d136216944d4492f83fa07fc49d8935125e15f442e89610b4a257a49ac1ff134e00c449a885d0ff2248448888d3133a16944cd493583fa07fc49a85058a0a234a4d3c1fd03fe039449c493b927615f442e89a693d710fc31882b713d503c67a290a30142025407849eb93d62c7c21f86310fd626620f3c1e7023e2c860ac819893d71cb462449df8b4a2d4a115c7d3261205ea06fc0df0455217e4f584e913bd0d6e1ad885e8817055484f41a98f2606b40d4840b07cd2b7620c8adc852b17e43c683f301160a54469890f12321b644008f3495fb0bb420e88551cd92bee2118d6c88c3180c2304aef8f2a044463c42958de2022c14a88d295c710049be496d883225b24f7d07d13dd1c5e38b86591ee11c261768229246e0514989465188ca3ffc265850b0e12194256ec1f317d52b6e49087f88973142c7e8846f09712b3e5678e9904a639d256cc011001a05d2568c0d5218d2b3e12c824b1d6d2b16562825b049e3ad24aec4af09662572562cecd04a63a9a55cc1831ba52ac601c84789553003c92e4a4785c61c322e6d2210b9a291a54dc0e7206929a68b880d894bb03448634a55a3a201ba4b3d3b312cd098613085e2949f067c1988198949b0bb499943d782b60f5a522c1511e7d0f5e0a88dc683cf480c8b1852081e33d342e485c703ce07941eb80c50a42327407849dda40a055c1e083a713b922e61f98275117125b60f7896c8c334fc405a8f9b25690c0e41a830310a9044617c81111b1d150630c85408d3331e434c4a43884a467a520c77f070928ce18681c0943345dc3d886f9063e0f9c6c582830de649cc84f4a1781ae12f24fec18f02fe37e24fdc84512411e06903805b0979143e63c850f206a05ca3a7d04527aa497a349c781218d17067058ab51c0d09fe2a3828d0c5609fc34987730e9e17023aac537246906ee20a83ed088a06ec44446b98eaa1ae437c86ff0e9e497c66947c18c3e1c6c3c7891d10b61f0436c41bb834a06ea4fcc759261d06ee07d82ed037527ce2048cdc93df41bc7be850e91f714dc06c48cf8ed2233a3aad23f0d721b043aa871f19a521a637c82828d37225c34d46998a16143423884cd003117069878c828627))) (q (q (ReplayFast.packedGroup 6 0x324863851d85fe0284318880889b70bfc265c2e101410ffe3c1859c874730cc17f8c5f01410dfe02d8056864709f4831425787fe23c207cc57f21fd02864db85ad0015018e8038172804b15fc9c7400b9866018c01f802501f22a240f884d300160eb40508a3681f3018c01284d300160eb45ae844f01f21f4c1728257014245d4217875f12d62c643ea8b1a84af134c00591bb146e25ac58b402580c6113c012825703e20eb419180a114450c8e894827783e228da12bc025089e018c5ae80f9182a0b9413b82570faa074c58c42578fa645d421783ff05ca0b9c12b8551084602f47fc883910c22c6c26d8bbe84ef1f4c8ba842f05ce0ffc2a8827703a6108c5e180bd1ff220e4565886109b503e60318025089e2d7407c8c71189103e61d690c3014203e208dcc270b5e2fea07cc3ad146e108c30b8323188d028608d90a3012a02840568196804b113c031802503e207d40188efb127100960318025089d038e4ba8834804b2d7401280311df6038c07c89b6838f1cc44db40f98fa603e4468832681f30c9c51b8277184e32ac62a40e38fa600c477d842f216626dc07c84cb0dba3fe441a8829146e071c61385b501c62fea0e3cc5511e500960188efb004a071c2f5803118e23fe451d883511d2151c1bf41c7988e00c40e389f918e24f920e3cc7111d100960188efb05ca071c018862b042600943018547017a17ac211861703b620d44ba8a36838f00c43158213188d00960e3874b276a02f41fd82750f1a108c30b81a707fe076c41a88391052206443082eb0ab63514974851d27ee0e8c0128bae8afb1c6c546457b8bd204522accf950f55148e60485af17dd14761fe890c89b709d479b42bd8246136a06fcc99117500964888f3d24ae19c43c680250846069c13a808510321bb415e873301bd066e0cd8f1689ff17ac2f38c28838f071c61444bb8b9634320a5c5eb0bce2a02031cb5d007e018c61986310b6e1f4c468817b0c563f2c5448be1184e2eec25d8a37029630541f787d303ee05ec78a80bd1152330c58b876905c625c4563414b97c207dc31885b7081205ec3e986091d223fb437c8b170296253445344bba37616c44db4063807e018c27f81f7150a13fc0fe81f70976272227fcbdb14da07c450a84bb880e3a4c2e2803088d31e844c84063889e00fc5ae806317c228dc1f78423252e3fe2227c03f15110a1e2998a7080c7018c22780e5216e13fa031c469050e12ec5ed8901225230d45888063181d12ee8dd84bb09ff1e844d544bba376228c9c742878b8a0a1c2118031114612ea143c2870062228c9cc44bb9582221c983874a88d32a14234844fa16e113a234c469050f046c85180a1012a02b414382e888d321749cf444f81ca00c21bfc60312e90c8e0d080f311f2067a180c11b139a428a15fc07103b50ace299864080e3012403881bc8507185c790891d097506a607289b4807f00fc5ae41698c5e10ec8638537056611a425f867d05ce4b7a0b1cad105ce4e0a075c661266d00fe01f8b8a80a349f4934403f807e014421d862f01d6431c97280c1021e2f8407ac3ad0341015e02b90dd24d101ee863862f0876241403d844f24d103ae028803f01ea0b9407541138c5e10ec86884ff24d103ae4ca80f5271a0b9407540f5936e431c06090cf0c5e10ec3c981ad01ea1e8408983ff05ce084c0b182f307460c0493f837f26561acc1418ad11b16196c52e8fd11f21058e86380c1087618bc97290cf06a206a431c928720ed044e07a87a1218e0304867862f08761e4c0d6939702c61024089932710d239f20b1c7a1219e431c31887ef1f8e0afc38b816105664c12089c60908124b940d683510d6e1cf49d240f5a18e030421d862f25ca433c3c981ad0062058c9b28c7901ea0ffc39886031f82151c095847106fe15ec191803c81eb05a401886312732044c3f782be81d718c401880f50fde03aa15fc62f08761e4c0d68fc71f8a0afc442450fa61a4c1227fd2dd21e51386270899e84f716b44ca4051807e09ec5f08c49085a1c9c4ee82e70eea0b941d683ff08ae455431887850fca13fc28785a500a22ec438d8ebf04522aea028c1230eb24c9c1a0805120c9143e3b68bba89ff1e14393837d11363afc5db8229157d13de27b89e288f72f6c2d58bc6871f1cd4973438189d22e6213dc03f04f60e3c23d8381064d11ee23d893908f628fc3d0838f08f610b417383ff0a3a1824172871b0ff2249443089e70a4602dc84f8f290ba613fc17983a307820584944845712ca1e8c28744ff8e361fe4492886113ce13fc17389d68a471094838451d885a0ffc31887e50e4e115c1d1871b0ff22494430851d0f0a28c4788876d1419147638d82e5084a1bcc05b907113c913fe03a8a0c89ef210c9c244f587f6279a23dc57d12010e3e1c7899484571024115438f8f42039450a427b807e09ec1938409070208ac3d08994870310243c887d3035a10b41728457136e0e8c3d08609143109ee13d8381136d0d4e263835287031e842d885ad0b6a309c61989f917f509ee01f827a86a7484c2c0852284f709ec4ca89bf0e361fe4494892510c20d4a1bfc5df0ff50d4e212878f085a0b9c1ff81a50c621f9439382e508ae0e8c3ba8ec112120fe413a9071110602dc37987851e220d4c4c34355922220a41fe8fbb25d21e7c04180f30dd6) (ReplayFast.packedGroup 6 0x28345d190db25722eaa044c02506da15fc23d8b9b2572241c91b408585fe009403c836d003a00fc1d682e7022d01e617f801d001601c62d28c26803b00741264049921e2464790880105e90076012801d20ce01c41b68cfd003a009403883a70246012483382df08320db403c8085260e22244888a3d055a4a4a042c01d05fe009483382df009201c41b683a700f24a442a98177188e083c17e407993ce095494884190c2e0bfc01281230aa605dc9498743163a1e7410782bf121d01c60248419029a0bfc012801d20ce154c0bb8079252201c4983888711123c844148085177648dc517408585fa311a038c04905fe009400e906700f24a4420c82df0c2e154c0bb8255163a067478b81db041e01c44f34079829a0b7c012801d05c2048c31887910c0a10243ac88d1264e1fb421c85790aee453c34385d10bba15249d5834324be1f4498d873f0e16083411588cb018e4a1a024c14d004a007483382e10c2e01241b68c87010a19045f3847b142a14b41458078810b007401282e120ce0b7c024836d074e2be464388d712222f9c9fc874311a6284c1aa8bcc80930534012801d20ce0b8430b8af9142a17b402481c70c822f9c296847b0b760a2c5e74049804a0b8400e814d15f2419c30b80490c8211ec95c8078809323547908049140e48dc508404991ae20a446a8f210c2e154c17f802502ee0fe40df81bd011202140b081db03b2012406e8108829b0b7c17f8025003a419c2a98177197e0af41419291029a311c1078a3705fb17ac20c86170d1a0afe15f8afe841f009409188291062222448d93bb12160e1c107414da522106430b855304aa067478b81db163a27945758a9500e23d6c0a6428385fe009400e906705c232fc64385470c2e048c2a9817715f22f9c1fd8283121e246479088011732284c20f82f583b20afe79082be85074fe446987431fbe2f320e3c8d51e422e6491b8bd8833b369c58e4161883e2e6200ec025033a101c0d58631003a10e40e3843f05061fbc7a285c50e6e171c3e691c724fa05820e3c19d004a0b8400fc5c5272100760ce801f004a0bd400e83a7060100760e387851136007217ac0250b8a0672165c5eb0bce2c32141c0252376067658b801f1512067451b42218c2e17b4580864108320a0a0cecc2705960bd411084090f2200942d28c4918660bf45dd83a702be02fc0ce42fd8bda10641f686171602190414183a085eb0bd451b42f785c2285217acc270bda088430b85a518660c4c60a91331052235c17e422184422c5a165c2e117c10886110824d803e2a22110ca37276a093462382c905c200945f084190d1a312448e82210f7a233c5dd424d849a0b2661385a518650936012834d05c2311c5dd841f17c2309c126930684bb16cc225424f849e2c4a12ac5eb0bda27a2127c5a51615000e19e8003017d083e3a19292828b05142a241c7a7824f0c2d292b3176102fe1798dfd017e043a08bccbf02464c9c3ac819706822b6483240bf8362083a00fc025193e05540a786690baa171c4e984372402032417081ad0c6202fc1d7801f08121fb44f988d10f621a143a8831f065e44d47c184830f9631e447d8aaa803f009464f80bf032a31944e9843724021e1400e86690baa171c2e880c905c206b415881770c621fa46d88ddf0082007c08b831f065e0cac7c18e1f0f961a8c43d8230822f18c43f48ddf1cca15dc2af8c26817f02fc2048025193e055433485d50b8e274c1708437035a18c40d0810f04fa029440a40bf804a0b844e984372402327c0aa861301e2068479d810f276a4e449e0822b2522106c78a8ff2814b0cdc743402585fe028416e802480bb106498389e6805f3c8c559402591ca0bfc0508631004a00bc17085b6805f00943e988d1038d009605f805d05fe028416f86d51cae0b840728025014a331c12d825304b238b470f8e0f059200ba052c9d7151225540be8aa480bb02fc29b8e4f0c660bfc05082df05c2009402e80b701a20b2c70f80a511a21942052d39f273234941278cda80bb02fc17f80a105c214dc24980e50456134c0128db101b2010404180a504aa154c23281171c76131425e801908be4a0c02e87ca84ab14dc7278637273e1d2c9cc841907da112c44493f50ab5045e2a5811684771aac26286cf0cfe19f491a40bf85fe028431880bf04760b843f687ef08124c9c3ac84fb06261dec3a78fe10ba2143a11dc0bf05fe028411580250c62136c3f687ef08721024993875909f60c4c37c874f02de0bd416f83bb12ca0f7417b866511960064063823a845709f406184cd013202020b2c5371ffd02fe17f80a1017e4e3a0b0c43924be0b1c8bd40bf8c62147418982e10fdd00be1618d3e804b0bfc050802f01920092017c2ff01420b841154025804a21742c0802511a200bc1d1861105fe028416e84e0805f16041d1857f05fe028415880bf048e4c149c784930aa6119471d802f1c1e09741358e1f1cae195c7b08d2e817f0bfc0508437017e078a095c3f90bda06f205fc3a30afe0bfc0508025017e05940b08c79064649fc0958471213614dc98240bf804a180c2a98581074615fc17f80a1086e0d4417083bb1e524c1471685d30926119429b85071c7602fc7078255005d009601283a2845718c44db85b704561e82270c7a1134626cc32088d7105213822c0c2ff0142)) (q (ReplayFast.packedGroup 6 0x1346048b0b0a0a30b2026c42d0802013490b86630a42102a06ec079014e00fc0ea80dd024a045c2d28254822f01e40ea93c081bb033c03c81d5236a485c7b9810d012a14847a6909f2721033e03c80a7007e07540e680cf16a6045c9e0824f184209d406e89af1761033e03c81d5049e055403c80a7007e075413a81170b4a033c9e0871b090a2eda0aac079024b029c0ea81c6822f10fc03c81cd02130074318870081bb0fac1c482831862161c60640cf87124da41c687f71879029e3348c9f0192171c2e98155029e254404f89d50031022640886e313e901e603c8089014e033c21f887913a6090c16b40cf80f2022443c8c1f014e022403c810917c2274c01f90cf10f20dfc09c929f16a206945d78b09094e222c2c18cb0814f28a4044c07913a600fc43c8109146e4cec41488d70b4a02240b486df182102264e9803f267620a4444929f10f216940538bd880f3033c0ce80cf146e022403c810901ba049459c811715e5049601f83f516a63ce430781570e5a1c6c08583951e7e2a4a06ec0cf24164f02067ca37034a022401f80790212033c8aa8c2f01ba2eb458382ad169d03760848079185e0dc45d840cf834a00fc067812517ae037459c4125a402104c0ac81251a35033e01f81a5019e2f5c59c8af317a222e45cb40cf834a033c6128bad160e0a745a740cfa782033c573872d1655033e2748f1b08c5022603c81090d62327c0648c6502aa053c06782e10bda184c00e808902c2083c5d68c05160e2f4440b81b8841f17b41078bd705162f22107c5ed003a083c20d824d0c8214b406c80830a320c2c9f7424d91aa235c48e882909d24f2c573808b1749083e5878bb3181a10540dcc38921b505865b38b8717062dec210876d0a623f72044c5ed0c2631e406c852d0c82235446e891d100602241f78d1902c22e1a044cbd701122e5a0b0c46303722eca067ca2d14120dc45124079821201e401f8a3726761694413891d019e083c8aa87fc819f00fc99d882911120fd40b080cf2402104c0ac8449070e067a0b0c03f267620a42d2888907ea033c1e18449014e0e1c0b040a788c62cb445d8ae880f30b8403c8c9f029e0554358861318ca03242f38109003a029c13d824d0b4a09dc288933a84ef007448f8ade849b179c2d28c1316fa2e9c0818820814f184c2f3801d18f223ec06c852d0c82029c46b81851052106c20a933b16d501e61708c9f029e0554358861318ca03242f38109003a01e413b85a51422282c2768a1e80f3184c00e8c7901b20b7c29680790c810426084824d13a621e415e82bf03fa0b5e01f8c09034a4a7c5e98693185a093c5a98bb104ea107414a42bf944e0af612689d3007e21e408482bd03fa16946088bd90d2630e482a824e857b093443c85a5145d0a2e0d2801d16da2bcc045828b1672114c45c80b7240a2e5a145c3f5193e319409c8b9705da13a48298921070e20a451942838712224213dc5a517d21e3c30a828b04f6481490580b71796114c59d427b803a0a0c0d282bd057e2bd413d8ad2857f25246a98827123a25cc67d42bd972a2bc459b82ad93f61fe2145c01d050606943588bcb15ea022c6a984c7104e20b443f88af0aaa2332141c03f0d622dba13dc6c508a509de01f86b10b4a27fa084c109049a090e6138169a19e431c0608f4d22aa0dfc0a785a502d2090a126c109049a28da12ac5f1187109368aa820f034a0b8401f819d049a30bc5848baf1172307a126c613034a312421285a506fa1efc4908229976a2114588420f85c245545a981c78b4a2d620cec3a902c3055c0cf414d841208a473940dd81ba2b6a08bc275135d045644b82d6821328dc078c1fd17c1033e067920b2721033e309803f167a033c90180b717ca1c6c0c0827515f1033e5f28b3d034a033c4908af7108a2e6206ecaf3108a2e5a067c3810ff9029e2d78bc4811313a45ec40799426235446e891d100602241f680790836111c053883680f3276c5078a05082a31b200fc1f727710076067801f00621e8400e885d2759007603c801f00620074303827b08d1033e00f801d00f203943038a1303f6264a053c4e91775007e00f801d05fe00fc64f866901e210dc900807901ba08ac07a80cf03fa029a07ac155029e174423040dd803a0bfc00f803f0cd217542e385d10192327c0788437240206b403c8631019e07f405381231e7615d42bb831f06560f9c13e8f4d0c3211ac29e80d8819f0bfc01f86690baa171c2e88437240206b49c8847b02463cec2ba8577063e11ac19583e704fa150a044c85f13c5007e00f808910ba17149e14089803a007c03c93b8810b2b649f88fad016901e617f8079003e2a2203cc2e1007d007e00e81f103ea07dc042801f1266039442e8031131d007e00e81f7010a01e442e801e810b0bfc26583ad27ae01e613b801c80930bfc170800a803b012417f801d089d0126042807919fa012203cc07920ce0092024c2ff003a002c044808516ba01e42bf804901ea033c06e8a1481eb2f9c37b8a3c81bb11ec2dd82b7179d012617f801d001616ac0428b5d0846009403c81230aa618440bb804916061d0c9378115160902260128079024603d2024cb1d13ce0ff40248f3c810b0bfc00e8b5d084601e400580250eb24c9c1b686eb010a419c2d58b17011222ec3068887040e3c8495e9237070e) (q (ReplayFast.packedGroup 6 0x5744a891e50e2229fc083c01d0c62236c38687ef1e15034e02f8160812b04740cc405f821217a4155805d028a3b3c017804d022246d47b9822f242e0254056810d1d9e138c0838443090e12f426080d30cd6099c02f4109828a00bc02e804d021229e40fb841902d24a943a18cf9183505a600e804d005e042453c841903ee2e0460481690e2a306a0b4c747183504260b4805d028a00bc76791b5242e3dcc04a822f015a0424271841903ee185c1f6819f070e48944438f2103b602dc2918107090e017c260877904ce1952084c05d005e3b3c0844169805e013453c414b8cde06120a2c19b028a0b2402e814b023a311c20c81f702d106e620b8a5a829701340a2819b00ba0b2408e903f0106052c5474145805e0514608419d823a067481f414580ba0b2408e903f003a0134017819b14f207dc30883ed0c621c343f78e5d067605145d4819d8ade06620cdc05d1d9e0b220c2c415280d05a646986f1121e48647908387033505363788c34829707ac46940af87160c52017cbe100ba3a4c1f491b90152420c0a680af0c2e106401782cb029602dc94a402f9d260fa48dc80a92106106430b84ff029602dc01781da82970bc406c40af809a017484191b902960534428810d015e02a40b48a8b003a29f45308747058248f20b4c04d031a23ec088c11114e105860268a8e829b07dc08b41118b5e29f207ac42708462d0202ec05d17c10336073813480bb01741f781fd019a02dc08b86171e49033e0a8811080bb033c07a8617019a02dc20c81db1e42221c02e40dd884a1d8a066cbe1162e033c08b80cd01ba1bdc5ae40dd93ee037c4f240cd822e033406e8a36824b0b7c56340dd9e2a146a066cb17146e045c0678125026e05340c280dd019a30d415b8160819b10e430186310a8e18ac3f7936f0f9a1c74633846f0f9e15cc0798743019a311a0b0cbf50bda185c0b08c3481bb05a406e418584fe058c23285370d5612f426292071f2e016c0c28c330d4a2eea0c2c6b905be0bbc27d86ce82c703746194161912a0aca0a6c163045605340b08c32829b058c11581370c060074318818517ea2ffc2a3814d1742057c08882df0fda118455686d510ca08e40364185826e17b429985a082c716ac0b18bfb02d30adc62341638c0618c406e84650a6e1aac26287ed11ea2a820b0c4650a6e4c6425e84871f35056621180bd0a662f7a0abcf21123a055622e9328824b04945f0414d87de118c1108886828b0e240a24125822e28dc09b8c270832049209bc01d171504960818d1a822f013454440f5809a2722067c04d003d02262358579139e00f203cd05124d1013602680cf00f24a7c5dd807913a601340e58089130a00fc07a8117146e2c5c0d2841d04ea3e0414a8c14822f2f8420e8611052103d603c89d316b902260268079253e10ec31792e5219e053c30889d3003a431c0608f9b1e9a11c463c803d040e02240e58b31141a03d40b18b9a81eb2bac20b81fd0bda180c30681850dd614b434c4089809a01e421d862f25ca431c06090cf1e9a11c47cd814f18f200f44e9801d0c6202243cc8163132d03762d58bfa811301340e5807913a610ec31792e5218e433c0a7803f01823d347cd8089130a3e045f040898c2228dc2f681fd0112223c4588ab70d9101e603c804d177648141e0815701823e6c0cc407980f20134067cc33240603140608f9b164101e603c8c4901ea037427489250ffe248408b8b05019e2b5a08bc03f034a21145ae40dd9892037400e8c9f02720b845b982ed20a60e2c16f8aa681eb312406e804d03960bdc02681cb007e05544fb40dd809a072c00e80dd09d2248c438811706e207f43b68c9f0272232450140dd882a01e400e80dd03fa30745c881b9163d037602681cb147d033e38d85310c220d4a044c1fd08c501e6026801d039a01e401f80f5019e02245ac8c3b176e28c458981a505590226026801d01ea033c06e8079007e0734092878501122eec3cc86310eda13a449087e51ace04da092c04d039a007403c803f01ea03740448bc307ee17ac3c682ed083a28fc58f81a504ea220c48d879f0f3a1bac3a187550b56300a044c3f716ca022459883f709d217ac49089111e7a1e7c3a186eb0eaa16ac5a240898afe17ac044892112221e7c3ce86eb0e861d542d589f081eb180c79c92050782055c11185d301822bbc08889ef00323e6c9a840dd809a037407a8c39019f18b40ac85470b3a421c0678d17261d03d6026807901ba2d8c01f81cd189a28f45e081a5084a1e3c17684e91242215458e40dd81ba03d208bc0a7007d037600e804d00f200fc0e686310e4e045c0b0814d084a03748aa837d05ce33ec490892510c213dc0d2822881bb1fb406e8124829b01e4393816922aa100c1be8bb9162a13ec1738ac30eea087c0a641698fda03745ee4161809a01e401f81cd18922eec0aac4e9124228dc0d28137908a2c5a092c7850fda0e3a08bc04d00f21c9c01f81cd0c6210fc3f6811701ba0df451881fd1cc103763c88603035a037208bcc49014e2eea07ac04d00f22d7206ec62d240205642a3859d210e3f041e686b5026d033e2a38344814f0fac14140798cd2327c11580f4809b029c3188079009a433c0a7843b0c5e4b9486384d70a42254408c9429132d029e4e9804d80f207540e680a7019e037408b939116a6) (ReplayFast.packedGroup 6 0x18c42db81fd237228da005cbe100e230cc31586310b6e1f4c60a88e510f203e400f8a3701762e2c00582dd26de10e438e8b170f9a319c0b38a9881772f843e986310b6e239407c8a3707de01c46198879003e2a2460a8fcb177610541c480bb16ba0b748928b1682570c4c00541078dfe1be463340f99a9e25ea05dc1f7082e1162038c631017601c4170813280e302ec17080f90fa618c42db8b8b11a201c207cc0bb05c202ec4e98a890c6216dc3e98107146e03e45dd82dd162e01c435c8c1517c2027604e812481f3041c51b81f107ea17b431885b7017610e43e98be1246e335c07c88350ed220a47bb87cd05ba06fc38e871f0ba22c5c04593810d82305437f81e124bd03e69c48c26817703e409580bb0fa6058c2a88403064d058e0958107146e2eec0b1803f151207c41b88c4882c704ac5ae8bbb0176041c51b81a505ca2c5c45c8c48825702ec3e9842f22ea2e2c05d87d3045215442018b5d02c62614544842305ca2c5c1738ac7020e28dc1d4842f22ea1844104812b0b463804623824d0272067a095c2e50fa6154458b8107146e0f3c1d4861106f604e40ec883510520c3409542298fa602ec0b1898516ba1f4c217917517160b9c11442438daa33ba114cac71512090c5dd41638fa6058c0f88985151105ee10482750f1a1074176838b200a1e6c40d4163820e28da05dc0bb020e2f8451b85ed014226dc5ae8229171502ee0bd8be101762eec318824f1512041c51b85ed16ba18f415c857f0fa61a5c41a88291e324f2c07980830b4a309c30281630cea305445488c7162e1c4c206856b26a63e3205dcbe10c7a18c41278a8905721f4c2d28c2711a202ec5c54255a55e2bea127c7d3130a04ca121c38b04850936211878d034a0764181940a8487108c38441cb83962fa211dcf4d03c908a620b83e484472b646284107820e46e447281071a9e46e43e9897a820f088c4728327020e088e77d82b8820f1f4c15c842f05ca1cec17391750e1a2c5c3888ae3188e041c5c54221a372040a107c95b1429045e04d89b68223026c4ca40339ee600cc4c5410381362392080c57d14ad03166148103171902ce31d8e60816325245a0841d1739026e01782dd005e0b940628b5d0016026c05981f1016200bc2bd8c150b4a02ac61381230ce903165c58b5d17c2026c05981f1016217b401780bd022e3fe42bd8d5f188e20d460a852d10521c1467a916708ca309a059c02f05ca00bc05982ff02222a22059c221018a2f8401782e301662a2404d84171a3604041fa81fd0896221c86390cf10f24a7c05b813906fe2eec1da888b07120f248ed8e22818b00bc11080b114b2431c8678879253e03040628f4d06fe2d64051820f13bd088631887ed0e4e2d745f0809b03fa352c730420f9f3611ac0d08c59007a09b41da41eb876a068208dcf4d1971045e1f784230c2e07c47fc80bd106a0c3c0ef40b197f600bc16e80b081bb1f0c64140b1805e0b9404d80b103e217b408d40b1805e02c417f811103d502c65f080dd013600bc0fe80b1151102ce0888a62816318c443c849d253e02c4299853d01660b8c08940b1a18e03048678f4d132e26143828f5f022e2b4405840dd97f600bc16e80dc81e318142bb87190ae5037601782e5189203c404d85ed01ba2d72078c0f10135081e263852483d716ac0058a6283bf07dc9ca41db87d6379a04dc02f05ca28dc017882f1f3e353c16e90b703b6026c0ef81eb0af62d7c5a887650dbd07ae5a48c17180e20cc6f241df96ba15ec5bf409b946e00bc04d8a8883b72f840ed81f71511076e017809b146d02fe1d380be83ab064455c41cda3d2259a04ec4190139072e2bf8734838f188454e41af83e613f2008c00d0021027e009809e830b0fac0c2417d83e205f207ac41901e9066e0fa8d0282d305dc01240a185fe0282005c2ff001505860bb87a082b31e443d34157881a1ba20a2c1af0a9d004600886c8813f005c04f41378a72077a08bd1e10fda47e49048879253e18bc3928fb30fa1044616e803e805f00bc58b404d9892055c619402f805e013409b8145022e044478a81f10bda185c32088d7105244cc60a414585ce14dc232823a826f2fec08b811103e217b401782e1023705645ae4111805e013439d8a3682131aac36784c4809b013458b405f90960682026c02f003a017c77d811b02224e4c026838707520ec45dd8c27182a2e2c6238ac707e60bb43a386f104120c1a026c02f00be007408d8111009a0b840cf8a89184e069c2d28b8b188e2d7461983f30f1a379413a842302be0422088cefb12f611548da810d1ee62544271819f00b6285a084d01d1775017e6138117059204dc01785e70212017c0f89349188d017e51e811107520ec402f4111833e057c173805e8213045c164813707e600bc51b81f102120e1c1d483b1177604445634109a18604240cf411184122932084ccf5104e3c840f8813902be04249948cc88213185c0f8940919e9041e60a8c27158e1bc410487471d39017e1f98767141a276402f89150f39034e9a48c26815f039c0ba402f805e2f8204ac6f117c5017e1f98209015d00be0178b1680bb057c79f402f821200bc2f482aa805f01740268111012a29fc02f801d00ba044404a8711009a042406986f1005e041a088c01d009a01740a2810900be034c378802f02a6))))) (q (q (q (ReplayFast.packedGroup 6 0x14045cc4025809201c40998087004a2cf4017800b0e4e18c43cc87eb0e3602cc01f800b084a1c6c67d89211222379401787270c621e643f58eff17a626049c6408781f213cc00a4025946e01240838be2802b002c0128b8b010e0b845f08015013617b4005841b040a045a00ac015146d026e0058103013602842f683f5019205948e780fb105621ac0998397040a0f1418b8743005e4f8c474930f18750326005809b005e16b44df40bb9fee0bea050c167002b01c40b08169002a02842d685b51712058c5bc40a1802a01c40b486e4802b02ec03880a1072e10fc0178161010e002c3188015020e1fac064810b0c2a176c44788b102e215fc0b181270c8217ac2da8a7482e30284038800b010e00bc0b0843f072e005431881070fd6032405d893e8217002c043802f00e20584050843f072e005431881070fd6032405d8a8c819314044288e2d05be0eca00ac0bb00e2021c2d8801518be29f200ac00b014205ec30a8071072e0fac0858713087e05a4017816102ee021c31881070fd605f421b80c903c63a4c4288e2d01ce0f4400a8d3702e105f603885b1017616b453d417b817600bc043817b18be2a320bdc02f278102ee0178071001602841cb83eb244a221c48e8617017637dc3b4810b0e26021c20c81df016e151409c843f02d218c43f6843f02f902ee017807102c202ec00580a1108205ec0b193e28177002c038861701420e5c1f59225110e247420c81df016e151409c843f02d200bc04386310fda02ec0858df70e261da40bec17711ee38b411b83b6817700bc4738070814301245f0408796ba01c40be8087007e002c05081af146d0286024807102fa021c01f800b014202ec3fc820f125102ee212800b239e209c38d8cfe814300bc393807102c205f4005863123721fac6964087833629640cd800b013602845318087035202ec212819b005e002c0808cfb1242341c4e341af8dc2473a043c00b013602840cd8a63035202ec30a819b0016021c0248a6a810f1c6c04341a98016026c0cd894a817702ec0cdcb5d001631c40bec02f189105ee0178c3a82cf00bc51f4163815214dc0b141658016026c01789be826700bc5f440bb952200be01780bb02cd00be0998165005e002c318809b0352040a0b2c0bb02ca059e4e9803e82cb002c04d80bb02ca07dc0ff894282cb002c04d80bb005e297c0fa897c8267002c099802581360092099c0bb1715044600581108177002c03880bb0266059c51b85ed02fa16b41028a8902ca30ca0b3c73100e102ee0058103237202ea0b2c6770551049e054852d050e059426681271505058e0b284cd024d041e0058220817700bc03880bb03fe2f8205dc07102c202ec2d881070932309a083c071020e16c41fb80bb005e18c40b1816702f6106420a858514cd05ee005816101520e5c2d883f70bd6182c0bb84490ce6222444786eb122222c43ce86130e861904296850d0bb205ec53f930f0b2d05ee31581af0a8a04e42cf87790efa1dcc25c8bb082cf17ac0058161005e18c45ea8a6d0b0a2e6c0cd813b106a19e42da89110a5a0d2c5e3416380e2041c2d883f702660e5c30981630bd6002c0b081770b5a190454293050a5a48944448911069630820b1c00b1fe104ce0178be0820f01c405d8107151e058424c85b11859041e038802f17ce0fac00586310c2e21040d781071871049e98c8465118a049a095c419037102ee0998071017604ac1cb800b02ee0bfc01786310b0a0edc3f78e2c826743f4038412b801616c40b0802f142a2f542d68bdb0a6a16d45e340bb80e200bc0058631017633f451e85ad040a30e420a81078b0a2f0207cc00b013502ee0178be680e3002c08b402f85c200bc0058103042618ac04d90fe805f00bc0bb80a1171601c401781611df628da038c02f188e02ec0b0800b03f64d2461985b500e102ee2d6802e80e3309c29a8bfa805f0b94017404980163bec081402f801600bc4db403387120fac98e401fa0fa212c0e4400b80e2002c0248b8b00160b9c00f40318f1e1e34626401f80161f4c00f8031158e23944db8efb1d220e6451b8b17026617b40fd88e1177500c6005801f080600cc17f87d30aa203e497682e108ae2eec5638a89146e0b945ae8413034e07c41fa935f02562c5a00fc00b158e02ec0838bbb003e26dc0188efb146e17b40fd88e111e5007e0838bbb0716007a019c2ff070e00cc1dc8ac70267002c08384030fa623944db8efb1d22182451b8b170f620fd48e780fb04121d0c18c41078fa60c9c7e580ba80672b1c01987d3020e03e400583a901764554170840305fe0b949af8a89146e2c5c0d383f51776107c5ae812b85da082465382ff04ea24ac802823f0dd634e207cd1b901f100ce31f800b020e02ec8aa82ff05ca2a2458b81f1041200cc51b410780160ea41c38ac7003e2eea05dc0711865007e176800b064e10bc3e982e505c22c5c4c28b5d07e62a240d3817b003e42cc31587130f9a01d43b4835a803f01c461c400b8c6204cc03886310b6e30cc005801f02562e2a00fc01f17c21f4c31885b700163a4458b807118663f2c5dd8389017628dc08381bb136d041e5f080bb146e01c4619801f001621e454487d31f962eec1c486310b6e3a4458b86090c5625645ae843904fe1f3461381070d7d02ee31885b72372002a00fc00b17c2) (ReplayFast.packedGroup 6 0x66484580d90bae046c391827918ee0d9c6999074807b0b74007800d0146026c2fd853b0165004617182dd05ca06d4077800d0146026c0d081990022011c3c8840d1b4a1b5439381cf007a11cc11b80bb047a0ed465f8785264e122c3a986bb114102ee1b5815f06de122c35d80ba846f103437d88ea817702ec33241cfa752454414b83b50aea0d841b38d308167413440f40118a720042023c1a1036a03bc17180b32752011a059c2e305ca06d4077800d013606840cc80b317f6028c0e7823715b20e9c0b542378daa3c34312854702be1f4c1da8007080a08a41578ccf0e0e1234259849f1a3902ce8268ad10165011e8a880470aea1ce49bc422d82be0ed2114c3e104c106d62fd809a81df026c0d080ef0ba2189c2bb85750d1611e429c80ab17da292432640ef9b9606d417187610c921b543e980d71b9606642ec85dd0a8e449c0778405045103be0cc80ef0ec2035c06a85d91a1a00640ad81a105c60b941da4229800e06849d48229055e4eac2b2822084533fd4110c69d17f5087e1728be0843b172c85242178bfa1e5c6dd85d31b71084e2e59090841f2abc844402180423dfa102ca8903ff07bc51b416b809a2f820a2c5fb0c4e1e4c702848d1a42197c3bc814524d205ac24a41fd87de07bc20c854503b20e1c41a8d0b034104fe29d81f08253311c04d843f0f1a28dc4db86011ade2c5c0949083023a479460a9075010617d4378852d19ca131c29f8f4f129d04a63008c2720ea14ec2d38bfa81cb46f44db407d813601f40728ce702ee15fc0b7843f146e2a240f9825f10ba16a461340e580fa28dc6b78a89162e4fa40f98f21110e04a4623813f01ca1f4c54341fb89022fea072d3e9106a244442088d31716039460a413f988e08b46244129a7d23c8444381f3083246e42078c150612312409f8c27025208745c5413f8f1e20f207fcb8b01fe289a03ec09b00fa04fc2198853146d04fe04d807d0b522eec51b813f072205dc6d288b7087e35bc2bf878516ba309c6248b1710ba1e3c3b68b8b076e341457e407d813616a40bb857f087e28dc613850110ba2eec03e8b8b189200746cd407da19e0d4431c90c7018210ec3c986290c02214403e41f7813622ac5f041f583ea128424b8ee083eb3bbc2558ed883971cd40e58bdc83e319341e3864683c7480c1a285c901aa41320f0c2e30da9077e3148cf280070bcc0018dc283b718843a04033827607cc0198359110e170c9d341c98cd60d720dfc0bf227506ee1fc8859052506e632c930a835f2c6c2e78c1883530b5453b419b93ca3554510417998f631f40bc8c9281c3038456c93a482ff0c948f0876a82fb05fc6fd417b849628d20b8c2531c3505a610b86c282cf028c9f9416587e236ca0b1c24b1c36064c0c18e291faa37ba015c55f00550586313864f0c8d05564e8840f053e3dca0a7c61f0b7d052e30e813d0fe9002e005872a8267314423b41278246045e3ac857680cb1f4c2db8065003904560858a15022307cc4e4410b83f207b4536410797ce07cc0fc89ca82071de495d40f98c4a0c42071c8790fcd034e06c82df197103261f7912d1ac9028621c835e813b37ac0cf8183136d01ee2598e2680f31fe478d81da80e317f4264406d8ff22484492892710fa1ffc41d80a0809b026c018c0311b4a00c40388285082201343138a3717162a2462381ef019214e460a90550b76309c3e98c6a809b22fc45b90cf00f6053c03c4031986601340188c490bfe34ac45b88bf192a01b2018c04d116e22fc03883ed006202cc04e81a501a62e446268b65178630bc13a838905da2b5407140d380e2013445f809d0166034c00e87e71966029c5d58bc120aa2ec2069c629117e48c45c78b69170a25e45c083110b4e2de204ec3ed147e280c51e8a0d0fae0a0a026c071009a28dc07c8a89171631240698539013a3052069c0d3020607bc1b8878f083206941428bbb020e309c2f9933b104e3c8448e8977248e147c8884107845617fc3b080cf0c9a17442e9828d08c2012416f821f0472090c563410383de10649908c1481f32a240388a37189207bc0e98b5c809b01c451b801d151207bc20c804d0d1902ce3f393fa80f3431c21d8793035a01e2038cc3300e2026e0058c3e80f3045403c40719716026c0388a370166311c6248ad1116e18a445f8761130a2eec61387d319d9038e4338d568167311c62480b305ba2c5a064c761184e034c9a440b3819214e429d8a8916ba30545fd81ef0165032654480c901a71f4c32640c983de189c3b080d2816718747fc84c7090214bc05e8faa8137002c61f809b1715028630d8afb0e3602f4295409b80e22c5c20d87b70fce311c00e8a37186617e404d8a8903de4d2492c8c2718d617ec2e880e302a9026e3db88bf05ba1e145dd8b5d0e4e1b4c9734071962e002c61f80711b4a3122038c071001630fc6de8a89146e30540f784c70a2631c438d8015038d021e53e81ef144d01c60058c3f0bfe325445f82dd1a5630cc036c48b0f6e1c9c3c28bfb17762d743698d6a8093119493887a30ae500fe3e2877d205500be56781430f3601b2012c3eb029500766238be10fae312200ac7d30609002e0058015003a07fc08b401d8016005400e81fb022d007651b8049004a021c62f8bd9001604440b0882f003a2dc408880870266002c2d48d9b17a6)) (q (ReplayFast.packedGroup 6 0x114705817b1b09000639380d50a7601e471b818b095237648188e1b077a0eec36a82ff065a0d1c72980011c1501e66668fee80770b74393814503b900be172802f021607c40858dcb005e1d848e88097002235bc09884051a1e40d4074833d070e00ec16e82e30072191c32790e90bfe03cc32687d303ba0b941dd8d2100f22f9c083812b077e222441480e306ee28f2085c097007200bc32687d3007607746b7801105ba0b942ea85d70c4e18944d6810b070e23640968191028a04041be80f51fca3c8444383bf02db25cc5f24145830637ba096c01102de1dc41b388c082170b744d686250c4e025c017803b03ba35bc172812d0216045c080837d027a064c6f5412d807200440b78a9b0ee241e42b880d9080a0bcc151833c822f064c714410b93fa04040f9810a822717248ae409785ca00ec01781dd02e60b741718011025a045c0f083bb23a2044c04b80d915524fb208bc5fb0ec2174408b9074825b0ef40b941138156028c15193ed012f10144b4402f8a7214ec7dc80d7007607746b7801105ca00bc08980391fd6237c2b384790bf6196432d80970fa6190c0038229055e0f4c20285e3025a005c26840978bf61b043248627003a073c3f9402f8a7214ec7dc80d7007607746b7801105c60b7417280971fea11dc23c86590cb61a043458241028a1b04017815999de2b1a0a2c4790d1643a423b85fb1fea3ee43e98643000e05140ac8f2702dd05660b985fb03aa0dbc3e883bd27b61f9a0a2c56720f208a46844097801a00e40b6909702e60dbc04b8c970779025e7938f0d104a05141de87e714924c9a01dc011035a18a401d80d701aa14e429d8fef03ca41ac7dc83d903aa10cc0e68ff50bf6003c1a885471e1a0564383403b83fa01c401d8629035a004417182e5012e0eec1de8227086610141798039255a0d0c268868b040a1e4c8db81eb10ea15949d0420585ca18a40f841fd83ba35bc00882e503f90146874805083fb18a43b081f102e62a6c8674097812e030406c403b8d1e00ec327904c80d30eec03483bc83d710d487841e785b203620f0c5390bfa0b946de907483bb00444db41d5879a4ada077c0ef0962254a017c33f005e041a088c1110215073e54481f317c1059e15182a514a9042e0858a1282970e6c1c98b9a82470e6c1c88aa2822326dc0fc81108227062c0ea40e398163454515407980f2038c5ea8a6d142a2f6c0f6814a81c729b42118b3e80f30b041f88447111220a451b81f925d1015e26184c500b6058432c84908023026c00882e305ba0b9403c8d2b0bfe14ec32680e3192a18a445f813f0226015c261407985ca2f8404d8d6f05ca28dc008853b0c9a1f4c16e82c100f2171c83a8dbd0246305203cca3707de14ec32687d30c8e02cc2f2844b110e22247908829036a2a22011ca6b17ca108c31080bd03ba1c6c966401185ca2f84008807905ba026c0e78c9702ce0b8c0118c950916055e36a82208047078400882dd0136073c011815683c3026c6b78a36839f01c40e7416780f2008c04d8d6f05ba28dc0f386251b96055e60a82c102472a241f781ef089622244148d1501e606840cc838713c101e6011809b1ade004417182dd05ca01345c581e307d60b0403c8087157629f45a8839524a901e617182dd05ca004404d8d6f004601340f1815724a211fc3128dcb182a2e2c10282c103c201e4844895d0bfe11dc7f58c510342057c1c3812310462b244b68a8a80f317bc1608b8b07d614b40b38387088e208c4438889116620a403c89c713ee188405e820680f34cec0f78a4b14ae2a2c03c8da51519059e0d0819f01ce04d401b81391cd2292c4eb862103f9055e02686251b961b545c582050d3a11dc7f58c51045a0682091ca3913ee2eec9b48a268047026c6b7801105c60b7417287d30246008c0268b8b0c4a078c27585c90bfe055c0af815d02ce1b54102869d1fd607aa102cbf1155a29c44b68a1a82cf1f4c7f18e0515c200720abc1990b3e16749c38e848047026c3e9864d01aa035c16e80110246325c0b380230c52438c25d823a8047004416e809b0fa6048c64b81670c9a035406b8d6f05c60b9436a8157003a008c3138e6f0c92172c68680ad17f6449c34e41578fa617fc2758157146d008e3e9801d040a189c563907f19de0e9c01142178d1608ca0e7c53901562fb484a80d9155236da0dac419279606f404180f3130603620abcbfb07de0b0436a8a89158e30cc0f78157070e0e9c222933f1775055e96b907f24a2477462b41238a7202ac65980d91552085a077c953094a126c76a40bb840a2f82059c1ef15110046172809b0bf600446de919c80db2cf45358bd917ca33dc5cc40118022048c08e82e5016605aa00aca6b0c4230542638a130bee2f6459e8be500da00542c5406d982a284c59e8a6b17ca2f640d285f7098e1e3c03640b3802202cc0ca8123013617ec17182dd05ca422c78686250a8e356c2cf853b0fa61ad41da80071b061ddc1b1836904521c9c3f381570bc234ca059c0110246026c2fd811d02420b8c16e82e5033e087c026908b0a8e05740af853b047a1b5447f80479cd22b1a01ec0f503b900460da8011007a0b8c16e82e5008e0a9c04b8299034206647a683d7013633cc2e885d50bae189c2bb843d07ce0c7c1da4047802200f416e82e50136077c29d8cf30342) (q (ReplayFast.packedGroup 6 0x1b6a095c68115610326858854719b1028e00082e880672f840198c4707e207cc1c8841f038900ce5f081f303a200cc0958c49259220ec493813b0fa6028c06486d28277234461385a9019230ca095c03308122f840f9839101360f8c050cb5d0002256458b403397c207cc5c583eb027604ac62480a100662d72050c09b01421da40ed412b97162f840f9839112de04ac619413b82e6026a064c09b0c4a17fc324809b0fa61f740648c48825704ec1a3817703a2026c17f812b076e2f841f581f304be425c0b88f0d02e736943e983df189105c60bb86c7200e01846ea41059f1a04143d6416f8a76044c0a39085023211f43c041678dce178a0b1c48b224e067c90f414b834205cc4db414997f6166c7b7869c828b2fec36684890d3905062ee85d9073e16441c24029805204c64ae84c517f504be5fd86d512b900460088ac6825b2e2c095c39717c1048e7fa821708f1001626180048223116c5fd410b84e61ee2083c6270fc21e5a07fc5d30c9103ee3128113005900160028bfa81df22dc04d40e9826a0662071c0bd14863524431876910760952065cb8b188e1d1c61340c98c46032a055cc490da62eea04bc0971599028e62487bd151102762ff809a812f2af43a38a9e81232e2c1048b1680f7305454a86f1159100863c8802080cf019c21540698d3e4502033cc8500723c9a030cb8b01f603fa01dc475276613e2017c1f9019100a636786ab0da90016257800480431e4c00e8006800b12cc24f8eea8003026c1718005000200a417282dd1ade077436a862719e62f845448a37184e2d741a4869680030b8c010802905ca0b746b781dd000205b408083cb158e0df41cd802e800b0b7400080051aa100be56e83ef146d00461cd8be0800b000438982e505ba0b8c6b781dd005e00140108627158e004417182dd05ca01840488a6901b210d484987d080430b9416e82e3002235bc0ee802f00020014389853b0daa00ec563862700c200843b7907e8043189c0308793052e0a8403386a1004201a421a83730fa101a60a5809c80cf0ef49328069065a05e2030ccef25ae0a9414b83bd077601a410d92bf03d500ee1ab8061158d00a617282dd05c600446b781dd005e0004002802901aa14ec5688fef06ae1b540b684330776048c03d402985ca18a40f88629035a0b9416e82e3002235bc0ee802f0002001438990c70876433c93480531a8e3f8c01486d501de2ab4677878b052e34fc1de4029a19e49a47f184bc800b1c4c08a8a3703f205b456890cf24d23f8c25e8bfb0daa03ba000c02f05c60b7401490e9203e000429d84c48003000400281dd05ca00ec56881ce807735bc0ee800517f60b8c000802905ba43a480f802f00761274077403b85ca0452014c029000a000401781dd05ca00ec5fd81cf093a07d201dc029000a000401781dd1ade0b9429d8115219e49a47f184be80530014000862703ba35bc00882e305ca00a496f843b022100a63418005000200bc0ee8d6f00220b8c1728029031e3b1408883bb264a433a014c2e30daa14ec002802f03ba0b741428029029214ec249803b1d66011460040298002189c17186d519e600140ee8d6f00220b741728111218e433c93494010652025a002c0010c4e077400882e305ca001401480e900ce394c05586830146382a055ccbb25be0f6421a8069029638a2033c52d00220b8c16e82e521d2407c65b809103ce33bc03392d680530004002852d0c4e1e4c01781dd05c60b7414286bd0052128c33680ab01c62ab467984bf24a2386c022897f0282134c0b38e0a81c732ec29682e305ba05c4051825b1c1638a4151829705420d9453440ab89460b8c0718aad0a5a1af416e90e9236e02ac6fa8c1516ee137415182591c1102ae17180ab03ce00bc00882e305ca459c80b829b054a01a412440e381c603a61718ac681c714b416e86bd005e004417182e50122079c3f884bf19de4b5c91380668123004417182e505320a8c83f863500d100a6000802f005238da033c29700d100a63c9802f05c60b740148ac6800b00043c9802f05c60b740028e371c6243a429d8ab51c661654014ccad04b2096c1298e031c42042c7094005800200bc17182dd01d243a407191b70052124c002901f1c8d00a616e90e905c600a455a8e46805312ac002c2dd21d20b8c14281071afe079c0148e17025631d444c889f1026203c048800504a6019a095c4d31bea01ba083c285054603440a48da904b22502071c2dd01d243a400082e301ae035429c853b15a2038c2558bef01d214e429d800115a21e4c16e90e905c6035c06a80e309562ab412c825b04a6041c6ba8c531aee35e4085c29705420d946cb41078a76136453981c7168d038e55a8d811b5612a455a8041050a038c2728e51054a1b442e08cef028103a600082e305ba392c06b80d50a7214ec5688d851b5a03a425586d51ca503a6020828501c6139472c82a51c16050412582591c36135472940e3968602f453740a382c60964729409793fa061c0c78de31d52039c0978131014608646c88e8109be1bba000c1dd0322000203cc06117f500ee928803b09261b540fa403b80f2499401d817c80f300ec0c78ec8807714ec5fd400185ba1c9c0ee811705ba1c9c17282e300220774017803b0002392c65e8cbb1c6e0ef41dd913706c20d9c70d8d4d2196) (ReplayFast.packedGroup 6 0x5740a586d500be010c00c80911f4e011a048c14b02321b54071814b1fd61b5402f89c3146e02fc0488b81179e30244b68a78817f294c0f78af88123022c04880be814b19742c985990291023e03a80a30136189484581f1028e044c10987930872067c0a5806102a6023436a92df0d02036425e82d30b323f82031c9b7013603948b180750146026c31280510002067c0a58f3b02ba047c087818d04fa018c29d80d727921b5410885d901fe133c016807105b60834796809d067239a4041c9d70daa020c54b81be810724b4552407185a2037464185030e41018e03a80a30136052c0cf815d021e09f40d89163023e06340798f3b0c4a014400081f10c9a044c07d8793087246dc3e982db014a0ccc38687c30b36011c88980630f160944a078a7f012a01be0f7819a80c701ec4ec8acd13861572030c19f029604c40738c4e80a3018404d8051241601c404180ef00ea30542fb806f136e018c84581df1e1a151c06a87270fa61f9c83580f10eb22e2c08b8d5902d9018e038806f136e020c60a85f700a2482c03a80ef00c202c40d2800100c62f9457b8b3d17a62e641fc808b04ea03f40e08171104d01be0308051013618a403a813f03c5018e0fc87ae80c3026c028920b00e2020c0008ad114ba46dc43c89b7182a1c3403082a903f201bc0e78b17011644940c48d7080c3026c0288879136e2b4484591b700ea000407b405180e2020c0d9809b0c5203bc03a800100c614ec0ef8051086622fc7f789b701a20304113808f236e028c386869b00c207e407bc1e515ed018660a806f23a2073c236875d01ee01840658dda81ef0e941a0408f80e23054041809b00a222fc4db811b03f2000407b813d011e2c5a09ec0ef16b903de09e80ef16c604f40008b1d0236105c09e80830bee026c02888bf136e10cc7f780b700c6077c07b413d8106026c02888bf136e046c0fc80630a7618a407780010bfe192c5ae8b170fa632ba08dc09b00a210cc7f780b700e222fc4db806303be14ec041862901de01d40008bcf02362f9c2ff864b16ba2c5c5f287d3029d046e08d85f715f22cfc5ea808b0359046e3788af880a3026c031853b0c5201d40f880ab00e2305403a80ef0146026c03181df0a76020c0d98629000210ec8678a5d236e076c0dc89b706a207e4037805108f902ae03a8be080c7018c568809b0c520354794843301561e140388c1501de1c9c06b808300022c5c0458d511b41018e038808300ea000460a81eb023626dc03183c10916065c0fc81e101162c440c1813c832f2bdc5ec808b03f6060c6ca4063813618a403a8063219e07c2031c06303d601d407780a304de0364426800480c7046c1a8809b0c521d8408d89b7010606cc031411b83d601d407780a300e2020c04d8629192a1d8406c81e701820ebc08793c9042a046c0cb41eb80ea026c3148a5d03e1079e0d9816a83cb020c0388c15011617dc0778075167a2f4c04a81ad84ea06b20f0cd7d107e35fa038c071013506e643981b90f0e26320eec0750145020e51b809b010640420edd0c7018221e428a8031023e3a7a0c8c33102e5045e1db8191022d0756764883f1d8d074632d846f09a1073e01c8638812b01d40008af7012a30520e6c2031c7506fe6bd8c8d1b01024e64680931dd9064e10181a31b25060610180b9034636fc7d78dc082f349f47b7413d83f638f2085c20101263b8a083c3330269038e0c780390341031634a92ce817b14ec18d40838136180431480d701aa23f203ac001010601d40628b1880eb020c0628075020e2a2a03ac08301360b9c49880bd00ea031462580e3235202dc0a74107813624c404182e7017a01d40628c4b04ea038c39740c581361f8c5fe40758fc201d2041c0e3017a3054498809b020e09d437883fb11a6245c42b81bf0526020c4408a3680eb30543d984f118d2042c5648713147217942fd808b07f203140e08827105a216c42b8075051e2ef41048257171503163d98c2918d228e406280fd231e26da083c001162d03de0bc8c2901160fe483880fd0325038e04d87d317f902f604d827312620b8400085fd020e3bec09e908901ee1f4c6598c49151210943c781a7162e28dc6198d5119ee02f413a83f91776110421483a905d6038a07bc09b020e312407b8931220624c4000814f162d04f609e80f7800224c40e6809b020e312407b82e11262026c08391a9016e32cc3e9861b1aa2060207bc9310136041c8d480b719661f4c2fe827301ee422461b413d9df6026c0838931000204f43e981cf04ea2a243e9872f1891073e4b18a511636279c0f68c70827b026c08385fd04e624c40008e5b162e30cc09e8c48839b09d458b413d951204f44db41c7a7e203620bdc6271b9504f609e827515f63dec52140bf9b1232346c6400388121e442fe853905e60e9c00180bf02f615848a785090a161e8c10e41c5951628e420c81ef264106fe1fc915e83770ff427a41ad81fa06ea0c9d29b0381063e0c78e3f012638ca0c7c201191a38ba0c5cbe517b22e2c5358d29173103fe2e580fe830f0634108406b892601aa0c1c52f17f505f62568bfa806310fc018417b874e06fa0bcc71b1895027604e928880070e9c0014127887e0132034c605024d012e025806881632cd40584177813a4efa081c62b020505ce04e93da82e310743e0413b801a)))) (q (q (ReplayFast.packedGroup 6 0x50c4e1402d80a200040374023876a028c16682c3004617242ee809109d5006e36a83b50146008431289b7005a19143f38f2d00360b3402c802280373cb436a870d136e014c2ec85dd0a9a084402c82c724be0c7469f8667033233bc056859100f6006c01389031c8101662a385dd0bb21f442c785930266063a029c0dd041a0b6c1e883e104fa059a016c6d5076a13ac2e4802302b21b54196914f07b6063c0e68e0500c9008e3128f89005a1bd2007c007013626dc02880750002008c007805301460164386808d229e114401083b50daa023c03d809500c618d467782cd0586024403280b91c89024632187e71e5a1f4418e82350331023e36a805100ea009c05d82011c810236000870d00a6014403a83b50daa030403d809500c6063c89e91271cde33ba02cc9b7000e008c029809b00a201d40008da500b2023c36a87850017002c046408f876a102411181228017068c00582031da902360858ef1191a3b6a02cd1270912066424181910769014e03a83af02d5009e05c8eec801f0004007826f000a122c42681c6801f01d4028800f004e11dc0974027813617ec0294023800e026c4db80010a76008c02c8659011a009c25e408d80b2196404d853b00021a04013800480b301d4028809b0a76003c084847d0c9e014e04d811300ea0ed40349074801f003c0068ad90332043c1da4023813614ec0038387136e01441d78375024e014c111802280a7001c04d853b04de0014000804f8cb2009e2489121038d008e04d864d0fa6014403a81610315001e04d89b700a2000401180070a7606840cf802701ce2b6425e800502ea1a04687801300a605bc3a64007804626dc0138006804b2eec06580251715009e028819f0296016c057401f91ea1b32003c023136e007c16f809b00a201d4000819f0296039c0ba8013009e193406987d327e2070c00381ab01ca047418d8627087a0164013817f02a9016604d831b135a189c000870d013a2eec04a81af06760e24053837d03a9013e046809b136e007c0cf802300a2052c073817500b203cc09c82df0002023c0488f3b2792013c04e8f8f012a018c049818f0c4e09ac0bc835f0f924f6444b90e90eb9024e03a801d00e1024603a809b270e00c46358627135a00da047c08d01ae26dc00f809b0296008c16f80750002039408e8f73150e1c3400e808f0139023604d89b7029603cc0cf8139004600043e9808d1b4a0244038809501ca04745dd809306750246000870d0136035c0a58075013a3cec8f2803117c102364db801f00460232047c72700ea02c406b8051000206bc04a81a906761e3c57281a717760e24053818505da0df458888870db20a246c8408d85be026c393805100ea10f405887d3000e191432180d7033e052c073817500b2004c079813900021e143f38f73006e049c79d93c90812013c3da81b7064a023c0b3810114ca02446ae834f19d5013e2418529028a1a2413840378f0a05b40e580b91de9008e4db801f05be026c0288075000218940cf814b02ba008c04b808d0bfe369484484eb087a14ec04f80371f4a197455880a4806f054c0ae8feb014a166c04e85dd0906013c294824504e200dc9bb8107015a0a040b4409f9f2a46b424682710cb2120c01b920f02e60892046c9b7003e0b7c011809b033e052c000870d011a3c34326853b01c502364db801f05be008c000870d00e6026c0cf814b012e057431280750fce1e4c04685fb1e7633cc7cd81210a8e178c208855900fe00fc41280c9091a09c432c8224811b26dc00f80750fce1e4c000870d05be008c04d819f02ba052c04f808d01c73fac04e91ad0183080c0d18ede811b000400f870d136e0b7c01180090136067c0a5809702a6189412380510a76044c10985590b3602fc098826b00d6201c4028fb50e52030417f8135011a003c06940c18182348c738867b1d610306761867b1cfd02fe8e884b704e1027e0a590570b32027429d8c23097a1b2c01c8160813b3fac023409782a6057404d862500ea00043008147023a198c08c822f0ac613ac29d80d50e1a11dc05683cd0fce027c2ec80dd0fa2166402340238136052c079819f02a6057400080230c02171408e866309d60cec04a87d31776024e06580248047026c0a580f3033e04e40288001004617942ff80950352066c5aa8063083206f44138f211119008e04d814b01e6067c09c805100ea000427587d300e2369404980231679024e058814b01e604e40478a88812315a46c8408f96aa023c51b81ef037a3d6c12e408f96aa16f4042c1ff01074a9c12e407180a2000404a81a903362d5403184190896221c4448f2110524d540ec4047840602e476b40438cc219642418104803f26dc0cf804300a2052c073817500b2016c023809b136e052c000860101ca007c08e80710daa1f1c0028e6901ae3dcc386871100f6025c0498ee680e3026c30080750a7612f402fc4e320e9011e04d819f00a2052c073817500b2016c0298ad90002021406c853b0daa011c96b8e6900be419419c8321013a2b14037c09500c701bc0d44047808e026c03a84771e7600c455340478daa014403a89c3031d010e04d89b700a201d400086250146018c02f808f0a76035c06a86d5033e05740a98043001e09f40c385d901fe133c01680711cd20b6c1e68f2d0ac6048c041404382a6) (ReplayFast.packedGroup 6 0xd436b90eb250a02d200cc0750136006c05186d501b2030c16980c70046481c00f86810032033c23e40239a420f2a00fc0750136006c32680a3002a1b5406c80c7058a31fc2188001024e481c235803918ee007c6d28be90f1e30545c58a3717a62f642a08af6803f01d4000841100aa007a00dc8ef0135005604d8601002a006c7b9801f80ea026c47790748037026c300807501ae03442b7831b0332189c1178f6b0146072483a4015813618040ce8075002a14ec02f8130802b026c30081ab00ea1f1c098822101ae03547d3856301460f3c1e683d107aa0b6c7029027002618940a08fe8801726dc00383a701360394004819f02963cec09c815f02b6002c00a8f97013619343e98f41021e047c0798001000a07a4356889302ee01c404e8c41240d005600a809a80170e9c04d819f02be3cec00580158a764f24893815680170e9c04d819f02b6052c087811f02a2057c03a864d014610c40c6827d1f9e227416d4009800e002c179809b01ca0bfc4db805d07563ccc74f8f3f1e7603cc08f8139002a14ec011864d0bfe1f4c52380710036481c4db83ab048e0d1c23e84b7017e199c1bc800900d6202c1c1887711da0e740628ecc803712f43a48004802b017479f8e9f224e0eac79d8001002a3fac11085290139005604d83ab00ba3a7c79d8f3f0272005400d8feb00022d5407982f305be014437582c1146e02cc01280931f1e1f4c00f8d110895009609c809b086a36948a1807104421f4c5fb84b480373fac07982df00a2000404d85c70c1e189c0b1844d044214a404e809300361f4c00fcb55146e02cc225888711123c8441481d91a2a29e200ac09b07563cec5228e9f1e660bcc02e801f0b8e189c0118feb02c60054110402381363cec74f80750a7641d4903840923a2251a00fce9f1e66047c1d58f3b1e7e291402e809b00ea007c29d81f1240e310402b401f81363fac0b18221004a369400a400b813626dc003805d0756009c313800b18d63174799814b1b4a2a1c32690dd148e00c429d801e8017026c01387dd136e001c02e800b012a291c21a862707563ccc522814b007600b4011812b008d00ee04d814b148e025412380750a7633cc18d87111652146403081351df23674132826b00723aec74e8ee7008a28d2005c09b004e189c4db8127017a00ec04d89b7000e049c0ce80270fba06cc0008a4707560144799814b091e002c04e403b813626dc0038127033a1f1c799848b0441009e4db800701560eac04d80751e66291402e814b009a180433189510232158c00c83d120ea035404087e701fd0096523801f812a027200ac48f05be026c0288075000214a404e80950cc6005200dc043003d003e0288a88801706a460a8129029a2c42003c007013626dc03a800100160394007853b01ae3d0c7b991e501e63fac386801b04de030404a8027150e1f4c012402da04e22d43e84027803a009200dc0750769003e4db809b000e002c0728075076a026c30086470c4e193403a826f02621f9c76784e2801700040288007070e026c007800b0a7626dc32687d3211217942ff802d004e305400d8165082a328a013c9b7000e003c005809b0a7642242ff802d000219342f287d30c4a33cc028807517ce1e340dd879f121e245c48c88af100230545098af7011630545e98a1314d613bc0e0401b838a2c62005c09b001e001c1c389b700a201d4000801b0bfe369484484eb01ae03543e9800b048e0b7c137826904c60ebc05887270076068c013816d02022d542238887007e36ac0f787ba807f010402582bb109e00fc1c188471b0101060d38b551c32338c0294027936e366474b8dc5108e02e44038eef1f6a009c7fe80411e01014e0f7803f14022eec15a8ad48083082c3d189128077068c01d403f83de27da01dc19304063b847578dc1009640bc423400b801e026c4db801b0bfe422406b8da50c4a001c03a800101460ed436a9163197e102401d803f001605cc3ab8331065e05240cc93b11a8217640c3400b89060ffc052800a807f006c4db800f0136001c03a83b5197e17fc204803b014613ac3e9908901aa035c6d2838700a200047c4803f033239bc19881730dd61b5406b8001008206fc6778a9713b1010603a8be10a5a01440008b550b66111c44488ad182a021c08885ef09cd00fe7c489b7076a32fc204803b05621b540ae848d0d22120c0b980c1065e02ec0df8cef0302211c0208807100a3ed43948ffd046237fa00dc09b001e18940038387136e014403a80010036422c844864d0bca1f4c016870d03e200fc13783af004604c45ba87111fd647a40cc80d902723f5c05b83350fa2104c02988e31652111c0b28887147a3c840f781d680a73be40be8f02807f026c312807503e2422c05186d5025e008c0818feb07b61232016c09b0c9a1f4c84485e5070e014400080950352066c0168b55077e221c4448f21105206d200dc09b001e001c1c389b700a201d4000870d0042006c13783af08222dd401f80950352066c0168419088a221c4448f211052014c07989ed0331014e68a8c14807f01cc0608023004e00fc0ae848d0cb203ac0338474807f18940cc859f15623fac32e8f0d0ada00fc03f81d0804f151c2c881328047068c013401b80ea026c01080010e1a035406b800f000e26dc02886d50036008c01680c1229e)) (q (ReplayFast.packedGroup 5 0x2416f809b0a72372c006817b0c9a003c3e9860f0bfa014403a800120ea1e640018173149e04e40fb84190025002604d85391b96002c04c80d102f6193400787d30c1e17f4844805100ea000405189ad01ea3a7c1d78009021e067c79981390f0a28dc00a816d0396373c77e85171de900565aa81ef010500360058099013605ec29c864d0226003400787d31b96183c2fe908900a201d4000927502624a0c82f867d20ea00a420482df075e002419e89ad01ea067c25e82f3027200dc009cb550109002e04d817b0a72003c6e5860f00ea036400580b701460ebc0cf8139007a3c8441d8887124e01d404d85390c9a1f4c0bd80010a4e2d540ff89c4801b01d403487e68017026c29c8bed01b2362c6e585d70baa17f4844805100ea08ac06382cf021e0664070840920e9002674f83af1b9a043a002c09b000e17f429c908900ea002409d800b0146001442880a9021a063447d400580ea028c004809b0a72084c2fe9075001a001423386ff2171003604d85fd0a72422409d8dcb0bae175432688fb17da1ea40064005813617f429c864d0012044c109807520ea0124051908902760344009819f03320ed49c38015000a3e5c86e84910d523d9200ad0d921d6407c7b240138f2a0ed406681a0801b0b14167818d07ce212407681988017026c00385fd0a72422400681270015003604d85390c9a05ec03a91b90fcd002e16f80750136001c0bd85fd0a724224028800b1e7e01b2005c2df00ea026c003817b02da372c4d682470bfa14e400082130012422409d937500a2002c35380051f2e016c7f1827109220eac0ca920902ea072c06d8ea11bd200ac787400b8426044c32685fd04de41d40d080490199002604d85fd0a72422409b8012800f014403a8001013626dc00380090016005400c80170a760354051800d0027049c055400d82be0664009800d007208847d3848d1c0a1dfc7b2401382be06644258431003608847d38013026a4e1c17c8a410919004e1108fa702be067c01086250bf63c342a38c852162360c3bf83630fce12343d2801302ce155c4e182031959006e0af843108f23fac32d8f0d2826360c6708fa70fce0b6c1e88122802f006400a809b0002006c0988035016a005c00f815f211603a200fc01b002a000400c8131006a02d403b800527e203440ee843121ba3e5c16d401b80ea028c06c8019002a026c03a800105a604c4002801b003e314423e8023009d007e00a807502be05aa00dc0c70186026c000908b019e3e6c22880890319006600a801b003200049f880d100ea026c32680a308621b5400f920702be0f2c01187c3041d007e36a84b70d02) (q (ReplayFast.packedGroup 3 0x6001805100ea04540038001162e28dc3a28a888013026c07c800f0006014403a80070011003603c80028013003403c8008801f091c00540099576275c0048a4a801b01e4552400b81560494007800303e6001c0504009883200ba003c00300ea001c16f8010800f000c0558051000e014454480090156000c1c8800500022eec6198b1716ba3f2c0e98c48801302ac02880030002001c54487d3162e037c5ae400783e62a22002c0511512000c03a8001013600cc5f08b17177607cc03e93e907da20d47908add1052221c008812d1aca271416f8c270fa62d74468801d0c4e230c62e4003936e026c003800501ca) (ReplayFast.packedGroup 1 0x40028c328003026c000908b000e000a000c09b0a72305400380010155001e04d8625063614ec006800a800701d45f08009182a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33812 : (runProg 6 (evenMask 217) (s33812,get4 s33812 0) p33812).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h4 h39 h44 h56 h60 h68 h72 h80 h88 h103 h120 h124
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4709 u56 56) u60 60) u120 120) u124 124)
  have u81 := (R (R (R (R Z4710 u56 56) u60 60) u120 120) u124 124)
  have u33 := (R (R (R (R Z4711 u56 56) u60 60) u120 120) u124 124)
  have u97 := (R (R (R (R Z4712 u56 56) u60 60) u120 120) u124 124)
  have good : Claims4 f s33812 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3337,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z798 u8 8),(R (R Z5123 u56 56) u120 120),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u93 Z1529 93),(R (R Z5786 u60 60) u124 124),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2359 109),(R Z7400 u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z244,Z3595,Z244,Z244⟩,⟨(R u93 Z1088 93),Z5296,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u39 Z1770 39),Z6192,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2551 113),Z7518,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z476,Z3854,Z476,Z476⟩,⟨Z1309,(R (R Z5469 u56 56) u120 120),Z1309,Z1309⟩,⟨Z1963,Z6520,Z1963,Z1963⟩,⟨Z2778,Z7833,Z2778,Z2778⟩⟩,⟨⟨(R u4 Z573 4),(R (R Z4988 u60 60) u124 124),(R u4 Z573 4),(R u4 Z573 4)⟩,⟨Z1410,(R (R Z5622 u60 60) u124 124),Z1410,Z1410⟩,⟨(R u44 Z2191 44),(R Z6940 u80 80),(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R Z3046 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3422,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z932 u81 81),(R (R Z5161 u56 56) u120 120),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u29 Z1566 29),(R (R Z5840 u60 60) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z7434 u80 80),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨(R u72 Z284 72),Z3642,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u88 Z1132 88),Z5353,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u4 Z1828 4),Z6288,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u49 Z2589 49),Z7562,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z500,Z3882,Z500,Z500⟩,⟨Z1341,Z5509,Z1341,Z1341⟩,⟨(R u39 Z1996 39),Z6582,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R (R Z2834 u103 103) u120 120)⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),(R (R Z5026 u60 60) u124 124),(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨(R Z1439 u60 60),(R (R Z5668 u56 56) u120 120),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R Z2239 u108 108),Z7032,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3183⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3489,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z985 u81 81),Z5192,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1618,(R (R Z5864 u56 56) u120 120),Z1618,Z1618⟩,⟨Z2459,(R Z7456 u80 80),Z2459,Z2459⟩⟩,⟨⟨(R u72 Z328 72),Z3725,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R Z1172 u24 24),(R (R Z5405 u60 60) u124 124),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z6342 u80 80),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R (R Z2650 u56 56) u60 60),Z7629,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z524,Z4923,Z524,Z524⟩,⟨Z1357,Z5541,Z1357,Z1357⟩,⟨(R u45 Z2084 45),Z6668,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2942⟩,⟨⟨Z696,Z5056,Z696,Z696⟩,⟨(R u29 Z1469 29),(R (R Z5705 u60 60) u124 124),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2300 45),Z7131,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3237⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3540,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨Z1019,(R (R Z5243 u56 56) u120 120),Z1019,Z1019⟩,⟨(R Z1735 u33 33),Z6084,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2512 113),(R Z7485 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3767,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u88 (R u72 Z1235 72) 88),(R (R Z5439 u56 56) u120 120),(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z1939,Z6426,Z1939,Z1939⟩,⟨(R u113 Z2714 113),Z7755,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z550,Z4960,Z550,Z550⟩,⟨Z1389,(R (R Z5583 u56 56) u120 120),Z1389,Z1389⟩,⟨Z2156,Z6697,Z2156,Z2156⟩,(R Z2995 u124 124)⟩,⟨⟨Z768,Z5091,Z768,Z768⟩,⟨(R u93 Z1496 93),(R (R (R (R Z5747 u56 56) u60 60) u120 120) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2326 109),Z7207,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3300⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3353,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z894,Z5131,Z894,Z894⟩,⟨(R u93 Z1533 93),(R (R Z5799 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2363 109),(R Z7406 u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z264,Z3615,Z264,Z264⟩,⟨Z1105,(R (R (R (R Z5307 u56 56) u60 60) u120 120) u124 124),Z1105,Z1105⟩,⟨(R (R Z1812 u97 97) u103 103),Z6212,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2555 113),Z7540,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z483,Z3861,Z483,Z483⟩,⟨Z1318,(R (R Z5490 u56 56) u120 120),Z1318,Z1318⟩,⟨Z1972,Z6532,Z1972,Z1972⟩,⟨(R Z2782 u120 120),Z7846,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u4 Z579 4),(R (R Z4999 u60 60) u124 124),(R u4 Z579 4),(R u4 Z579 4)⟩,⟨Z1414,(R (R Z5640 u60 60) u124 124),Z1414,Z1414⟩,⟨Z2204,Z6949,Z2204,Z2204⟩,(R Z3050 u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3452,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z941,(R (R Z5175 u60 60) u124 124),Z941,Z941⟩,⟨(R u93 Z1580 93),(R (R Z5848 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2412 109),(R Z7440 u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u72 Z288 72),Z3651,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u88 Z1137 88),Z5375,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u44 (R u4 Z1833 4) 44),(R Z6306 u80 80),(R u44 (R u4 Z1833 4) 44),(R u44 (R u4 Z1833 4) 44)⟩,⟨(R u113 Z2603 113),Z7584,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z504,Z3886,Z504,Z504⟩,⟨Z1345,Z5521,Z1345,Z1345⟩,⟨(R u39 Z2002 39),Z6596,(R u39 Z2002 39),(R u39 Z2002 39)⟩,(R (R Z2838 u103 103) u120 120)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5041,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1445,(R (R Z5676 u56 56) u120 120),Z1445,Z1445⟩,⟨(R u44 Z2246 44),(R Z7074 u80 80),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3199⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3496,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z991,Z5199,Z991,Z991⟩,⟨Z1629,(R (R (R (R Z5870 u56 56) u60 60) u120 120) u124 124),Z1629,Z1629⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z7463 u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R u72 Z334 72),Z3733,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u88 Z1179 88),(R (R Z5413 u56 56) u120 120),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z6348 u80 80),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R (R Z2654 u56 56) u60 60),Z7708,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z534,Z4931,Z534,Z534⟩,⟨Z1362,(R (R Z5555 u56 56) u120 120),Z1362,Z1362⟩,⟨(R u109 Z2115 109),Z6676,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z2969 u60 60)⟩,⟨⟨(R Z719 u80 80),(R (R Z5070 u60 60) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1477 29),Z5718,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2314 109),Z7162,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3258⟩⟩,⟨⟨⟨(R u4 Z165 4),Z3564,(R u4 Z165 4),(R u4 Z165 4)⟩,⟨(R u88 Z1026 88),Z5257,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1751,(R Z6110 u80 80),Z1751,Z1751⟩,⟨(R u49 Z2523 49),Z7490,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3794,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R u88 Z1249 88) u120 120),Z5448,(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨Z1946,Z6432,Z1946,Z1946⟩,⟨Z2731,Z7761,Z2731,Z2731⟩⟩,⟨⟨Z557,Z4965,Z557,Z557⟩,⟨Z1393,(R (R Z5595 u60 60) u124 124),Z1393,Z1393⟩,⟨Z2172,Z6712,Z2172,Z2172⟩,Z2999⟩,⟨⟨(R Z774 u80 80),Z5100,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1500,(R (R Z5751 u60 60) u124 124),Z1500,Z1500⟩,⟨(R u45 Z2331 45),Z7288,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3373,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z920,Z5142,Z920,Z920⟩,⟨Z1552,(R (R Z5804 u60 60) u124 124),Z1552,Z1552⟩,⟨(R u45 Z2383 45),(R Z7412 u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z270 u8 8),Z3619,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1117 u24 24),(R (R Z5311 u60 60) u124 124),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6232,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2575,Z7544,Z2575,Z2575⟩⟩,⟨⟨Z489,Z3874,Z489,Z489⟩,⟨Z1327,(R (R Z5495 u56 56) u120 120),Z1327,Z1327⟩,⟨Z1976,Z6552,Z1976,Z1976⟩,⟨(R Z2786 u120 120),Z7851,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u44 (R u4 Z583 4) 44),Z5006,(R u44 (R u4 Z583 4) 44),(R u44 (R u4 Z583 4) 44)⟩,⟨Z1419,(R (R Z5651 u60 60) u124 124),Z1419,Z1419⟩,⟨Z2230,Z6988,Z2230,Z2230⟩,(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3458,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z959 u17 17),(R (R Z5180 u60 60) u124 124),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u93 Z1590 93),Z5852,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2435,(R Z7445 u80 80),Z2435,Z2435⟩⟩,⟨⟨Z292,Z3677,Z292,Z292⟩,⟨Z1148,Z5380,Z1148,Z1148⟩,⟨(R u4 Z1837 4),(R Z6315 u80 80),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u113 Z2613 113),Z7592,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z508,Z4907,Z508,Z508⟩,⟨Z1349,(R (R Z5529 u60 60) u124 124),Z1349,Z1349⟩,⟨(R u39 Z2032 39),Z6612,(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u49 Z2901 49)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5046,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1456,(R (R Z5690 u60 60) u124 124),Z1456,Z1456⟩,⟨(R u44 Z2255 44),(R Z7081 u80 80),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3207⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3506,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z998,(R (R Z5218 u56 56) u120 120),Z998,Z998⟩,⟨(R u88 Z1637 88),Z6036,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u49 Z2490 49),(R Z7474 u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z3741,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R u88 Z1183 88),Z5419,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R (R Z1920 u97 97) u103 103),Z6378,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R Z2677 u120 120),Z7731,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z541,Z4941,Z541,Z541⟩,⟨Z1370,(R (R Z5568 u56 56) u120 120),Z1370,Z1370⟩,⟨(R Z2133 u97 97),Z6682,(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z2979⟩,⟨⟨Z724,Z5077,Z724,Z724⟩,⟨(R u93 Z1486 93),Z5732,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2318 109),Z7169,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3263⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3575,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1039 u68 68),(R (R Z5273 u56 56) u120 120),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1756,Z6136,Z1756,Z1756⟩,⟨(R u49 Z2527 49),Z7496,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z455,Z3813,Z455,Z455⟩,⟨(R Z1278 u17 17),Z5455,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z1950,Z6444,Z1950,Z1950⟩,⟨Z2754,Z7785,Z2754,Z2754⟩⟩,⟨⟨Z562,Z4972,Z562,Z562⟩,⟨Z1400,(R (R Z5604 u56 56) u120 120),Z1400,Z1400⟩,⟨Z2182,(R Z6902 u80 80),Z2182,Z2182⟩,(R Z3023 u60 60)⟩,⟨⟨Z781,Z5105,Z781,Z781⟩,⟨(R u29 Z1504 29),(R (R Z5770 u56 56) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2335 45),(R Z7305 u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3408,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z926,Z5147,Z926,Z926⟩,⟨(R u29 Z1556 29),(R (R Z5813 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z7417 u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨(R u72 Z277 72),Z3635,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u88 Z1124 88),(R (R Z5336 u56 56) u120 120),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u44 Z1823 44),Z6256,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2579 49),Z7554,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z496,Z3878,Z496,Z496⟩,⟨Z1333,(R (R Z5504 u56 56) u120 120),Z1333,Z1333⟩,⟨(R u39 Z1986 39),Z6568,(R u39 Z1986 39),(R u39 Z1986 39)⟩,(R u39 Z2804 39)⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),(R (R Z5018 u60 60) u124 124),(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨Z1427,(R (R Z5659 u56 56) u120 120),Z1427,Z1427⟩,⟨Z2235,Z7023,Z2235,Z2235⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3464,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z979,(R (R Z5188 u56 56) u120 120),Z979,Z979⟩,⟨(R u93 Z1594 93),(R (R Z5860 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u44 Z2452 44),(R Z7451 u80 80),(R u44 Z2452 44),(R u44 Z2452 44)⟩⟩,⟨⟨Z314,Z3688,Z314,Z314⟩,⟨Z1166,Z5397,Z1166,Z1166⟩,⟨Z1850,(R Z6330 u80 80),Z1850,Z1850⟩,⟨(R u113 Z2617 113),Z7622,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z512,(R (R Z4918 u60 60) u124 124),Z512,Z512⟩,⟨Z1353,Z5535,Z1353,Z1353⟩,⟨(R u72 Z2071 72),Z6654,(R u72 Z2071 72),(R u72 Z2071 72)⟩,(R u113 Z2927 113)⟩,⟨⟨Z688,(R (R Z5052 u56 56) u120 120),Z688,Z688⟩,⟨(R Z1463 u124 124),Z5697,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R (R u44 Z2267 44) u60 60),Z7096,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,Z3216⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3533,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u4 Z1005 4),(R (R Z5232 u60 60) u124 124),(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨Z1712,Z6068,Z1712,Z1712⟩,⟨(R u113 Z2506 113),(R Z7479 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R u72 (R Z401 u68 68) 72) u80 80),Z3762,(R (R u72 (R Z401 u68 68) 72) u80 80),(R (R u72 (R Z401 u68 68) 72) u80 80)⟩,⟨Z1193,Z5429,Z1193,Z1193⟩,⟨Z1931,Z6408,Z1931,Z1931⟩,⟨Z2681,Z7737,Z2681,Z2681⟩⟩,⟨⟨Z545,Z4952,Z545,Z545⟩,⟨Z1381,(R (R Z5574 u60 60) u124 124),Z1381,Z1381⟩,⟨Z2146,Z6692,Z2146,Z2146⟩,Z2991⟩,⟨⟨Z747,(R (R Z5085 u60 60) u124 124),Z747,Z747⟩,⟨(R u93 Z1490 93),(R (R Z5739 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2322 109),(R Z7198 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3274⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3586,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1076 93),(R (R Z5282 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1761 u97 97),Z6164,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2531 49),Z7512,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z469,Z3843,Z469,Z469⟩,⟨(R u93 Z1292 93),(R (R Z5461 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1957,Z6504,Z1957,Z1957⟩,⟨Z2768,Z7809,Z2768,Z2768⟩⟩,⟨⟨(R u4 Z567 4),Z4977,(R u4 Z567 4),(R u4 Z567 4)⟩,⟨Z1406,(R (R Z5614 u60 60) u124 124),Z1406,Z1406⟩,⟨(R Z2186 u108 108),(R Z6935 u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3042⟩,⟨⟨Z789,(R (R Z5112 u60 60) u124 124),Z789,Z789⟩,⟨(R u29 Z1508 29),(R (R Z5780 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2339 45),Z7349,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3339,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z799 u8 8),(R (R Z5124 u60 60) u124 124),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u93 Z1530 93),(R (R Z5787 u60 60) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2360 109),(R Z7401 u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z247,Z3596,Z247,Z247⟩,⟨(R Z1091 u81 81),(R (R Z5299 u56 56) u120 120),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1789 u33 33),Z6196,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2552 113),Z7519,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z478,Z3855,Z478,Z478⟩,⟨Z1310,(R (R Z5470 u60 60) u124 124),Z1310,Z1310⟩,⟨Z1967,Z6524,Z1967,Z1967⟩,⟨Z2779,Z7834,Z2779,Z2779⟩⟩,⟨⟨(R u44 (R u4 Z574 4) 44),Z4989,(R u44 (R u4 Z574 4) 44),(R u44 (R u4 Z574 4) 44)⟩,⟨Z1411,Z5632,Z1411,Z1411⟩,⟨(R u44 Z2197 44),(R Z6941 u80 80),(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R Z3047 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3427,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z933 u81 81),(R (R Z5162 u60 60) u124 124),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u29 Z1567 29),Z5841,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2398 45),(R Z7435 u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u72 Z285 72),Z3644,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u88 Z1133 88),(R (R Z5360 u60 60) u124 124),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1830,Z6292,Z1830,Z1830⟩,⟨(R u49 Z2590 49),Z7578,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z501,Z3883,Z501,Z501⟩,⟨Z1342,(R (R Z5517 u56 56) u120 120),Z1342,Z1342⟩,⟨(R u39 Z1998 39),Z6584,(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R Z2835 u120 120)⟩,⟨⟨Z618,Z5027,Z618,Z618⟩,⟨Z1440,(R (R Z5669 u60 60) u124 124),Z1440,Z1440⟩,⟨(R Z2240 u108 108),Z7033,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3195⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3491,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z986 u81 81),Z5194,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1625,(R (R Z5865 u56 56) u120 120),Z1625,Z1625⟩,⟨Z2469,(R Z7459 u80 80),Z2469,Z2469⟩⟩,⟨⟨(R u72 Z329 72),Z3726,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u88 Z1175 88),Z5407,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R (R Z1869 u68 68) u108 108),(R Z6343 u80 80),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R Z2651 u56 56),Z7692,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z528,Z4924,Z528,Z528⟩,⟨Z1358,Z5542,Z1358,Z1358⟩,⟨(R u45 Z2090 45),Z6672,(R u45 Z2090 45),(R u45 Z2090 45)⟩,Z2946⟩,⟨⟨Z714,Z5057,Z714,Z714⟩,⟨(R u29 Z1470 29),(R (R Z5706 u60 60) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2304 45),Z7158,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3242⟩⟩,⟨⟨⟨(R (R u4 Z162 4) u8 8),Z3542,(R (R u4 Z162 4) u8 8),(R (R u4 Z162 4) u8 8)⟩,⟨(R u88 Z1020 88),(R (R Z5244 u60 60) u124 124),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R Z1736 u33 33),Z6092,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2515 113),(R Z7486 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3773,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u88 (R u72 Z1239 72) 88),(R (R Z5440 u60 60) u124 124),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨Z1940,Z6427,Z1940,Z1940⟩,⟨(R u113 Z2719 113),Z7757,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z551,(R (R Z4962 u56 56) u120 120),Z551,Z551⟩,⟨Z1390,(R (R Z5584 u60 60) u124 124),Z1390,Z1390⟩,⟨Z2161,Z6704,Z2161,Z2161⟩,(R Z2996 u124 124)⟩,⟨⟨(R Z771 u80 80),Z5096,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1497 93),(R (R Z5748 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2328 109),Z7244,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3306⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3355,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z904 u17 17),Z5132,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u93 Z1534 93),Z5800,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2364 109),(R Z7407 u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z267,Z3616,Z267,Z267⟩,⟨Z1112,(R (R Z5308 u56 56) u120 120),Z1112,Z1112⟩,⟨(R (R Z1813 u97 97) u103 103),Z6214,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 Z2556 113),Z7541,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z485,Z3866,Z485,Z485⟩,⟨Z1321,(R (R Z5491 u60 60) u124 124),Z1321,Z1321⟩,⟨Z1973,Z6536,Z1973,Z1973⟩,⟨(R Z2783 u120 120),Z7847,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u44 (R u4 Z580 4) 44),Z5000,(R u44 (R u4 Z580 4) 44),(R u44 (R u4 Z580 4) 44)⟩,⟨Z1415,(R (R (R (R Z5647 u56 56) u60 60) u120 120) u124 124),Z1415,Z1415⟩,⟨Z2205,Z6951,Z2205,Z2205⟩,Z3051⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3454,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z953,Z5176,Z953,Z953⟩,⟨(R u93 Z1581 93),(R (R Z5849 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2420 109),(R Z7442 u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u72 Z289 72),Z3671,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1138,Z5376,Z1138,Z1138⟩,⟨(R u4 Z1834 4),(R Z6308 u80 80),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u113 Z2604 113),Z7585,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z505,Z4904,Z505,Z505⟩,⟨Z1346,Z5525,Z1346,Z1346⟩,⟨(R u39 Z2003 39),Z6600,(R u39 Z2003 39),(R u39 Z2003 39)⟩,(R Z2839 u103 103)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5043 u56 56) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1447,(R (R Z5677 u60 60) u124 124),Z1447,Z1447⟩,⟨(R u44 Z2247 44),(R Z7076 u80 80),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3202⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3498,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u4 Z992 4),(R (R Z5204 u56 56) u120 120),(R u4 Z992 4),(R u4 Z992 4)⟩,⟨(R Z1630 u24 24),(R (R Z5871 u56 56) u120 120),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2485 u80 80),(R Z7464 u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z340,Z3735,Z340,Z340⟩,⟨(R u88 Z1180 88),(R (R Z5414 u56 56) u120 120),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u109 Z1905 109),Z6350,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2670,Z7711,Z2670,Z2670⟩⟩,⟨⟨Z536,(R (R Z4934 u60 60) u124 124),Z536,Z536⟩,⟨Z1365,(R (R Z5556 u60 60) u124 124),Z1365,Z1365⟩,⟨(R u109 Z2116 109),Z6678,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z2970 u60 60)⟩,⟨⟨(R Z720 u80 80),Z5071,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1483 29),Z5719,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2315 109),Z7163,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3259⟩⟩,⟨⟨⟨(R (R u4 Z166 4) u8 8),Z3566,(R (R u4 Z166 4) u8 8),(R (R u4 Z166 4) u8 8)⟩,⟨(R u88 Z1028 88),(R (R Z5264 u56 56) u120 120),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1753,(R Z6112 u80 80),Z1753,Z1753⟩,⟨(R u49 Z2524 49),Z7491,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3797,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1254,(R (R Z5450 u56 56) u120 120),Z1254,Z1254⟩,⟨Z1947,Z6434,Z1947,Z1947⟩,⟨Z2734,Z7770,Z2734,Z2734⟩⟩,⟨⟨Z559,Z4966,Z559,Z559⟩,⟨Z1394,Z5597,Z1394,Z1394⟩,⟨Z2179,Z6895,Z2179,Z2179⟩,Z3015⟩,⟨⟨Z776,Z5101,Z776,Z776⟩,⟨(R u29 Z1501 29),Z5754,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2332 45),(R Z7296 u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3375,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z922,(R (R Z5144 u56 56) u120 120),Z922,Z922⟩,⟨Z1553,Z5806,Z1553,Z1553⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z7413 u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨(R Z273 u8 8),Z3620,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R Z1119 u24 24),Z5320,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1818,(R Z6234 u80 80),Z1818,Z1818⟩,⟨(R u49 Z2576 49),Z7545,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z491,Z3875,Z491,Z491⟩,⟨Z1328,(R (R Z5496 u60 60) u124 124),Z1328,Z1328⟩,⟨(R u39 Z1978 39),Z6556,(R u39 Z1978 39),(R u39 Z1978 39)⟩,Z2787⟩,⟨⟨(R u44 (R u4 Z585 4) 44),(R (R Z5008 u56 56) u120 120),(R u44 (R u4 Z585 4) 44),(R u44 (R u4 Z585 4) 44)⟩,⟨Z1421,Z5652,Z1421,Z1421⟩,⟨Z2231,Z6995,Z2231,Z2231⟩,(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3460,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z960 u17 17),Z5182,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u93 Z1591 93),(R (R (R (R Z5857 u56 56) u60 60) u120 120) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u44 Z2440 44),(R Z7447 u80 80),(R u44 Z2440 44),(R u44 Z2440 44)⟩⟩,⟨⟨Z293,Z3680,Z293,Z293⟩,⟨Z1160,Z5381,Z1160,Z1160⟩,⟨(R u44 (R u4 Z1838 4) 44),(R Z6316 u80 80),(R u44 (R u4 Z1838 4) 44),(R u44 (R u4 Z1838 4) 44)⟩,⟨(R u113 Z2614 113),Z7608,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z509,Z4910,Z509,Z509⟩,⟨Z1350,Z5530,Z1350,Z1350⟩,⟨(R u39 Z2035 39),Z6616,(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R u49 Z2902 49)⟩,⟨⟨Z671,(R (R Z5047 u56 56) u120 120),Z671,Z671⟩,⟨Z1460,Z5692,Z1460,Z1460⟩,⟨(R u44 Z2257 44),Z7084,(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3208⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3527,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u4 Z999 4),(R (R Z5219 u60 60) u124 124),(R u4 Z999 4),(R u4 Z999 4)⟩,⟨(R u88 Z1643 88),(R Z6042 u80 80),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2492 49),(R Z7475 u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u72 Z383 72),Z3756,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u88 Z1184 88),Z5420,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1924,Z6380,Z1924,Z1924⟩,⟨(R Z2678 u124 124),Z7733,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z542,Z4942,Z542,Z542⟩,⟨Z1375,(R (R Z5569 u60 60) u124 124),Z1375,Z1375⟩,⟨Z2136,Z6683,Z2136,Z2136⟩,Z2982⟩,⟨⟨Z729,Z5079,Z729,Z729⟩,⟨(R u93 Z1487 93),(R (R Z5734 u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2319 109),(R Z7173 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3264⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3581,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1042,(R (R Z5274 u60 60) u124 124),Z1042,Z1042⟩,⟨Z1758,Z6148,Z1758,Z1758⟩,⟨(R u49 Z2528 49),Z7497,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z459,Z3823,Z459,Z459⟩,⟨(R u93 Z1281 93),Z5457,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1951,Z6448,Z1951,Z1951⟩,⟨(R Z2755 u56 56),Z7789,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z563,Z4973,Z563,Z563⟩,⟨Z1401,(R (R Z5605 u60 60) u124 124),Z1401,Z1401⟩,⟨(R Z2183 u108 108),Z6911,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3037⟩,⟨⟨Z783,Z5106,Z783,Z783⟩,⟨(R u29 Z1505 29),(R (R Z5771 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2336 45),(R Z7306 u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3318⟩⟩⟩,⟨⟨⟨⟨Z35,Z3410,Z35,Z35⟩,⟨Z927,(R (R Z5153 u56 56) u120 120),Z927,Z927⟩,⟨(R u29 Z1557 29),(R (R Z5814 u60 60) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2394 45),(R Z7419 u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z281,Z3637,Z281,Z281⟩,⟨(R u88 Z1125 88),(R (R Z5337 u60 60) u124 124),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u4 Z1825 4),Z6272,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u49 Z2586 49),Z7556,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z497,Z3879,Z497,Z497⟩,⟨Z1335,(R (R Z5505 u56 56) u120 120),Z1335,Z1335⟩,⟨(R u39 Z1987 39),Z6572,(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u39 Z2807 39)⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5022,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1430,(R (R Z5660 u60 60) u124 124),Z1430,Z1430⟩,⟨(R Z2236 u108 108),Z7027,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3169⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3465,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z981,(R (R Z5189 u56 56) u120 120),Z981,Z981⟩,⟨(R u93 Z1595 93),(R (R Z5861 u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u44 Z2453 44),(R Z7452 u80 80),(R u44 Z2453 44),(R u44 Z2453 44)⟩⟩,⟨⟨(R u39 Z316 39),Z3697,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1167,(R (R Z5399 u56 56) u120 120),Z1167,Z1167⟩,⟨Z1856,(R Z6334 u80 80),Z1856,Z1856⟩,⟨Z2626,Z7624,Z2626,Z2626⟩⟩,⟨⟨Z518,Z4919,Z518,Z518⟩,⟨Z1354,Z5536,Z1354,Z1354⟩,⟨(R u72 Z2074 72),Z6656,(R u72 Z2074 72),(R u72 Z2074 72)⟩,(R u113 Z2928 113)⟩,⟨⟨Z692,(R (R Z5053 u56 56) u120 120),Z692,Z692⟩,⟨(R Z1464 u124 124),(R (R (R (R Z5702 u56 56) u60 60) u120 120) u124 124),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R (R u44 Z2268 44) u60 60),Z7122,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,Z3233⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3536,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u4 Z1009 4),Z5233,(R u4 Z1009 4),(R u4 Z1009 4)⟩,⟨Z1723,Z6072,Z1723,Z1723⟩,⟨(R u113 Z2507 113),(R Z7481 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z406,Z3763,Z406,Z406⟩,⟨Z1200,Z5430,Z1200,Z1200⟩,⟨Z1935,Z6412,Z1935,Z1935⟩,⟨(R u49 Z2682 49),Z7739,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z546,Z4953,Z546,Z546⟩,⟨Z1382,Z5576,Z1382,Z1382⟩,⟨(R u44 Z2150 44),Z6693,(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z2992⟩,⟨⟨Z748,Z5087,Z748,Z748⟩,⟨(R u93 Z1492 93),(R (R Z5740 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2323 109),(R Z7199 u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3280⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3589,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1077 93),Z5292,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1762 u97 97),Z6170,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2532 49),Z7514,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z471,Z3847,Z471,Z471⟩,⟨(R u93 Z1293 93),Z5462,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1960,Z6512,Z1960,Z1960⟩,⟨Z2769,Z7810,Z2769,Z2769⟩⟩,⟨⟨Z568,Z4978,Z568,Z568⟩,⟨Z1407,Z5618,Z1407,Z1407⟩,⟨Z2187,(R Z6936 u80 80),Z2187,Z2187⟩,Z3043⟩,⟨⟨Z790,Z5113,Z790,Z790⟩,⟨(R u29 Z1509 29),(R (R (R (R Z5783 u56 56) u60 60) u120 120) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2356 109),Z7373,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3351,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z803 u8 8),Z5126,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u93 Z1531 93),Z5796,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2361 109),(R Z7403 u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z255,Z3613,Z255,Z255⟩,⟨Z1095,(R (R Z5300 u60 60) u124 124),Z1095,Z1095⟩,⟨Z1799,Z6200,Z1799,Z1799⟩,⟨(R u113 Z2553 113),Z7523,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z480,Z3856,Z480,Z480⟩,⟨Z1315,(R (R Z5478 u60 60) u124 124),Z1315,Z1315⟩,⟨Z1969,Z6525,Z1969,Z1969⟩,⟨Z2780,Z7835,Z2780,Z2780⟩⟩,⟨⟨(R u44 Z575 44),Z4990,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨Z1412,(R (R Z5635 u60 60) u124 124),Z1412,Z1412⟩,⟨(R u44 Z2198 44),(R Z6942 u80 80),(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R Z3048 u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3430,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z934 u81 81),Z5172,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u29 Z1568 29),Z5842,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2409 109),(R Z7436 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u72 Z286 72),Z3647,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u88 Z1134 88),(R (R Z5369 u56 56) u120 120),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u4 Z1831 4),(R Z6294 u80 80),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u49 Z2591 49),Z7582,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z502,Z3884,Z502,Z502⟩,⟨Z1343,(R (R Z5518 u60 60) u124 124),Z1343,Z1343⟩,⟨(R u39 Z1999 39),Z6588,(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5039 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1441,Z5673,Z1441,Z1441⟩,⟨(R u44 Z2243 44),Z7047,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3197⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3493,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z988 u81 81),Z5196,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1627 u24 24),(R (R Z5867 u60 60) u124 124),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2475,(R Z7460 u80 80),Z2475,Z2475⟩⟩,⟨⟨(R u72 Z331 72),Z3729,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u88 Z1177 88),(R (R Z5409 u60 60) u124 124),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z6344 u80 80),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R Z2652 u60 60),Z7693,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z531,Z4925,Z531,Z531⟩,⟨Z1359,(R (R Z5547 u56 56) u120 120),Z1359,Z1359⟩,⟨(R Z2107 u33 33),Z6673,(R Z2107 u33 33),(R Z2107 u33 33)⟩,Z2952⟩,⟨⟨Z715,Z5062,Z715,Z715⟩,⟨(R u29 Z1473 29),Z5711,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2312 45),Z7159,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3244⟩⟩,⟨⟨⟨(R (R u4 Z163 4) u8 8),Z3553,(R (R u4 Z163 4) u8 8),(R (R u4 Z163 4) u8 8)⟩,⟨(R u88 Z1022 88),(R (R Z5254 u56 56) u120 120),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1749,Z6096,Z1749,Z1749⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7487 u80 80),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z429,Z3774,Z429,Z429⟩,⟨(R u88 (R u72 Z1241 72) 88),Z5441,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨Z1943,Z6428,Z1943,Z1943⟩,⟨(R u113 Z2720 113),Z7759,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z555,(R (R Z4963 u60 60) u124 124),Z555,Z555⟩,⟨Z1391,(R (R Z5585 u60 60) u124 124),Z1391,Z1391⟩,⟨Z2170,Z6708,Z2170,Z2170⟩,Z2997⟩,⟨⟨(R Z772 u80 80),(R (R Z5098 u56 56) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1498 93),(R (R Z5749 u56 56) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2329,Z7283,Z2329,Z2329⟩,(R (R Z3311 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3357,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z906 u17 17),(R (R Z5135 u60 60) u124 124),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u93 Z1535 93),Z5801,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2365 109),(R Z7409 u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R Z268 u8 8),Z3617,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1114,(R (R Z5309 u56 56) u120 120),Z1114,Z1114⟩,⟨(R (R Z1814 u97 97) u103 103),Z6220,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2557 113),Z7542,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z486,Z3868,Z486,Z486⟩,⟨Z1322,Z5492,Z1322,Z1322⟩,⟨Z1974,Z6548,Z1974,Z1974⟩,⟨(R Z2784 u120 120),Z7848,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u44 Z581 44),Z5001,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1416,(R (R Z5648 u56 56) u120 120),Z1416,Z1416⟩,⟨Z2209,Z6953,Z2209,Z2209⟩,(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3455,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z954,Z5177,Z954,Z954⟩,⟨(R u93 Z1582 93),(R (R Z5850 u60 60) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2421 109),(R Z7443 u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z290,Z3672,Z290,Z290⟩,⟨Z1140,(R (R Z5378 u56 56) u120 120),Z1140,Z1140⟩,⟨(R u44 Z1835 44),(R Z6310 u80 80),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2605 113),Z7587,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z506,Z4905,Z506,Z506⟩,⟨Z1347,Z5526,Z1347,Z1347⟩,⟨Z2030,Z6608,Z2030,Z2030⟩,Z2893⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5044 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1451,Z5687,Z1451,Z1451⟩,⟨(R u44 Z2249 44),(R Z7078 u80 80),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3205⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3503,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z993,(R (R Z5205 u60 60) u124 124),Z993,Z993⟩,⟨(R Z1631 u24 24),(R (R Z5872 u60 60) u124 124),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z7466 u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z343,Z3738,Z343,Z343⟩,⟨(R u88 Z1181 88),(R (R Z5415 u60 60) u124 124),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u109 Z1906 109),Z6370,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2675 u120 120) u124 124),Z7718,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z537,Z4937,Z537,Z537⟩,⟨Z1368,Z5557,Z1368,Z1368⟩,⟨(R u109 Z2121 109),Z6680,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z2972 u60 60)⟩,⟨⟨(R Z721 u80 80),Z5073,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1484 93),(R (R Z5721 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2316 109),Z7165,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3260⟩⟩,⟨⟨⟨(R (R u4 Z167 4) u8 8),Z3572,(R (R u4 Z167 4) u8 8),(R (R u4 Z167 4) u8 8)⟩,⟨Z1030,(R (R Z5265 u60 60) u124 124),Z1030,Z1030⟩,⟨Z1754,Z6120,Z1754,Z1754⟩,⟨(R u49 Z2525 49),Z7493,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3799,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1255 29),(R (R Z5451 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1948,Z6436,Z1948,Z1948⟩,⟨Z2743,Z7782,Z2743,Z2743⟩⟩,⟨⟨Z560,Z4967,Z560,Z560⟩,⟨Z1395,Z5601,Z1395,Z1395⟩,⟨Z2180,Z6896,Z2180,Z2180⟩,Z3018⟩,⟨⟨Z778,Z5102,Z778,Z778⟩,⟨(R u29 Z1502 29),(R (R Z5757 u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2333 45),(R Z7298 u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R (R Z3315 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3382,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z923,(R (R Z5145 u60 60) u124 124),Z923,Z923⟩,⟨(R u29 Z1554 29),(R (R (R (R Z5811 u56 56) u60 60) u120 120) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2385 45),(R Z7414 u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u72 Z275 72),Z3632,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1120,(R (R Z5323 u56 56) u120 120),Z1120,Z1120⟩,⟨Z1821,Z6244,Z1821,Z1821⟩,⟨(R u49 Z2577 49),Z7552,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z492,Z3876,Z492,Z492⟩,⟨Z1329,Z5498,Z1329,Z1329⟩,⟨(R u39 Z1983 39),Z6560,(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u39 Z2801 39)⟩,⟨⟨Z594,(R (R Z5009 u60 60) u124 124),Z594,Z594⟩,⟨Z1424,Z5654,Z1424,Z1424⟩,⟨Z2232,Z7001,Z2232,Z2232⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3462,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z962 u17 17),(R (R Z5184 u60 60) u124 124),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u93 Z1592 93),(R (R Z5858 u56 56) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2444,(R Z7448 u80 80),Z2444,Z2444⟩⟩,⟨⟨Z298,Z3682,Z298,Z298⟩,⟨Z1164,(R (R Z5386 u56 56) u120 120),Z1164,Z1164⟩,⟨Z1845,(R Z6320 u80 80),Z1845,Z1845⟩,⟨(R u113 Z2615 113),Z7618,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z510,Z4912,Z510,Z510⟩,⟨Z1351,Z5531,Z1351,Z1351⟩,⟨Z2067,Z6620,Z2067,Z2067⟩,(R u49 Z2907 49)⟩,⟨⟨Z682,(R (R Z5048 u60 60) u124 124),Z682,Z682⟩,⟨(R Z1461 u124 124),(R (R Z5694 u56 56) u120 120),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u44 Z2260 44),Z7087,(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3209⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3528,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u4 Z1003 4),Z5226,(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨(R u88 Z1650 88),Z6052,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2496 49),(R Z7477 u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z3758,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1187,(R (R Z5427 u56 56) u120 120),Z1187,Z1187⟩,⟨Z1925,Z6382,Z1925,Z1925⟩,⟨(R (R Z2679 u120 120) u124 124),Z7735,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z543,(R (R Z4948 u56 56) u120 120),Z543,Z543⟩,⟨Z1376,Z5571,Z1376,Z1376⟩,⟨(R u44 Z2138 44),Z6684,(R u44 Z2138 44),(R u44 Z2138 44)⟩,Z2989⟩,⟨⟨Z732,Z5082,Z732,Z732⟩,⟨(R u93 Z1488 93),(R (R Z5735 u60 60) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2320 109),(R Z7191 u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3267⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3582,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1044 29),Z5275,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1759 u97 97),Z6150,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u49 Z2529 49),Z7498,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z460,Z3830,Z460,Z460⟩,⟨(R u93 Z1286 93),Z5458,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1953,Z6496,Z1953,Z1953⟩,⟨(R Z2756 u56 56),Z7792,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z564,(R (R Z4975 u56 56) u120 120),Z564,Z564⟩,⟨Z1403,Z5606,Z1403,Z1403⟩,⟨(R Z2184 u108 108),(R Z6932 u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3038⟩,⟨⟨Z784,Z5109,Z784,Z784⟩,⟨(R u29 Z1506 29),(R (R Z5775 u56 56) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2337 45),Z7312,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3413,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z930 u81 81),(R (R Z5154 u60 60) u124 124),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u29 Z1564 29),(R (R Z5815 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2395 45),(R Z7421 u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z282,Z3639,Z282,Z282⟩,⟨Z1127,Z5342,Z1127,Z1127⟩,⟨(R u44 Z1826 44),Z6274,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2587 49),Z7558,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z498,Z3880,Z498,Z498⟩,⟨Z1336,(R (R Z5506 u60 60) u124 124),Z1336,Z1336⟩,⟨(R u39 Z1990 39),Z6578,(R u39 Z1990 39),(R u39 Z1990 39)⟩,Z2828⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z5023,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R Z1437 u60 60),Z5662,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R Z2237 u108 108),Z7028,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3181⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3467,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R Z983 u81 81),(R (R Z5190 u60 60) u124 124),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1604,Z5862,Z1604,Z1604⟩,⟨(R u44 Z2454 44),(R Z7453 u80 80),(R u44 Z2454 44),(R u44 Z2454 44)⟩⟩,⟨⟨(R u39 Z320 39),Z3704,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R Z1169 u24 24),(R (R Z5400 u60 60) u124 124),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z6336 u80 80),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z2628,Z7625,Z2628,Z2628⟩⟩,⟨⟨Z519,Z4920,Z519,Z519⟩,⟨Z1355,(R (R Z5538 u56 56) u120 120),Z1355,Z1355⟩,⟨(R (R Z2077 u103 103) u120 120),Z6660,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R u113 Z2933 113)⟩,⟨⟨Z694,(R (R Z5054 u60 60) u124 124),Z694,Z694⟩,⟨(R Z1465 u124 124),(R (R Z5703 u56 56) u120 120),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2297 45),Z7127,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3234⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3538,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1016 88),Z5234,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1729,Z6080,Z1729,Z1729⟩,⟨(R u113 Z2508 113),(R Z7482 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3764,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u88 (R u72 Z1230 72) 88),Z5432,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z1936,Z6416,Z1936,Z1936⟩,⟨(R u113 Z2708 113),Z7742,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z547,Z4954,Z547,Z547⟩,⟨Z1383,(R (R (R (R Z5581 u56 56) u60 60) u120 120) u124 124),Z1383,Z1383⟩,⟨(R u44 Z2151 44),Z6694,(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R Z2993 u124 124)⟩,⟨⟨Z750,Z5089,Z750,Z750⟩,⟨(R u93 Z1493 93),Z5742,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2324 109),(R Z7200 u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3293⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3591,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1082 93),(R (R Z5294 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1763 u97 97),(R Z6174 u80 80),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2549 113),Z7516,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z472,Z3848,Z472,Z472⟩,⟨(R Z1304 u81 81),Z5463,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z1961,Z6514,Z1961,Z1961⟩,⟨Z2770,Z7813,Z2770,Z2770⟩⟩,⟨⟨(R u44 Z569 44),Z4980,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1408,Z5619,Z1408,Z1408⟩,⟨(R Z2188 u108 108),(R Z6937 u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3044⟩,⟨⟨Z793,Z5114,Z793,Z793⟩,⟨(R u29 Z1510 29),(R (R Z5784 u56 56) u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2357 109),Z7390,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3352,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z883,Z5127,Z883,Z883⟩,⟨(R u93 Z1532 93),(R (R Z5798 u56 56) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2362 109),(R Z7405 u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z256,Z3614,Z256,Z256⟩,⟨Z1101,(R (R Z5304 u60 60) u124 124),Z1101,Z1101⟩,⟨Z1800,Z6204,Z1800,Z1800⟩,⟨(R u113 Z2554 113),Z7531,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z482,Z3857,Z482,Z482⟩,⟨Z1316,Z5488,Z1316,Z1316⟩,⟨Z1971,Z6528,Z1971,Z1971⟩,⟨(R Z2781 u120 120),Z7844,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u4 Z576 4),(R (R Z4998 u56 56) u120 120),(R u4 Z576 4),(R u4 Z576 4)⟩,⟨Z1413,Z5637,Z1413,Z1413⟩,⟨(R u44 Z2199 44),(R Z6944 u80 80),(R u44 Z2199 44),(R u44 Z2199 44)⟩,(R Z3049 u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3451,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z936,(R (R Z5174 u56 56) u120 120),Z936,Z936⟩,⟨(R u29 Z1569 29),(R (R (R (R Z5847 u56 56) u60 60) u120 120) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2411 109),(R Z7438 u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u72 Z287 72),Z3649,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u88 Z1135 88),(R (R Z5370 u60 60) u124 124),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u44 Z1832 44),(R Z6295 u80 80),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2602 113),Z7583,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z503,Z3885,Z503,Z503⟩,⟨Z1344,Z5519,Z1344,Z1344⟩,⟨(R u39 Z2001 39),Z6592,(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R (R Z2837 u103 103) u120 120)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5040,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1442,Z5674,Z1442,Z1442⟩,⟨(R u44 Z2244 44),(R Z7069 u80 80),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3198⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3495,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z989,Z5197,Z989,Z989⟩,⟨(R Z1628 u24 24),(R (R (R (R Z5869 u56 56) u60 60) u120 120) u124 124),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z7462 u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u72 Z332 72),Z3732,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u88 Z1178 88),(R (R (R (R Z5412 u56 56) u60 60) u120 120) u124 124),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6346 u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R (R Z2653 u56 56) u60 60),Z7701,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z533,Z4926,Z533,Z533⟩,⟨Z1360,(R (R Z5548 u60 60) u124 124),Z1360,Z1360⟩,⟨(R u109 Z2110 109),Z6674,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2965⟩,⟨⟨(R Z718 u80 80),(R (R Z5069 u56 56) u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1474 29),(R (R Z5714 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2313 109),Z7160,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3246⟩⟩,⟨⟨⟨(R (R u4 Z164 4) u8 8),Z3563,(R (R u4 Z164 4) u8 8),(R (R u4 Z164 4) u8 8)⟩,⟨Z1024,(R (R Z5255 u60 60) u124 124),Z1024,Z1024⟩,⟨Z1750,Z6100,Z1750,Z1750⟩,⟨Z2522,(R Z7488 u80 80),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z434 65),Z3793,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u88 (R u72 Z1244 72) 88),Z5447,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨Z1945,Z6430,Z1945,Z1945⟩,⟨(R u113 Z2726 113),Z7760,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z556,Z4964,Z556,Z556⟩,⟨Z1392,Z5591,Z1392,Z1392⟩,⟨Z2171,Z6709,Z2171,Z2171⟩,(R Z2998 u124 124)⟩,⟨⟨(R Z773 u80 80),(R (R Z5099 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1499 93),(R (R Z5750 u60 60) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2330 45),Z7285,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R (R Z3312 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3359,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z907 u17 17),Z5137,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u93 Z1536 93),(R (R Z5803 u56 56) u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2382,(R Z7410 u80 80),Z2382,Z2382⟩⟩,⟨⟨(R Z269 u8 8),Z3618,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R Z1116 u24 24),(R (R Z5310 u60 60) u124 124),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1815 u97 97),Z6228,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2558 113),Z7543,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z488,Z3873,Z488,Z488⟩,⟨Z1323,Z5493,Z1323,Z1323⟩,⟨Z1975,Z6550,Z1975,Z1975⟩,⟨Z2785,Z7849,Z2785,Z2785⟩⟩,⟨⟨(R u4 Z582 4),Z5005,(R u4 Z582 4),(R u4 Z582 4)⟩,⟨Z1418,(R (R Z5650 u60 60) u124 124),Z1418,Z1418⟩,⟨Z2229,Z6987,Z2229,Z2229⟩,(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3456,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z957 u17 17),(R (R Z5179 u56 56) u120 120),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u93 Z1583 93),(R (R Z5851 u60 60) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2424 109),(R Z7444 u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z291,Z3675,Z291,Z291⟩,⟨Z1146,(R (R Z5379 u60 60) u124 124),Z1146,Z1146⟩,⟨(R u44 (R u4 Z1836 4) 44),(R Z6312 u80 80),(R u44 (R u4 Z1836 4) 44),(R u44 (R u4 Z1836 4) 44)⟩,⟨(R u113 Z2612 113),Z7591,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z507,Z4906,Z507,Z507⟩,⟨Z1348,(R (R Z5528 u56 56) u120 120),Z1348,Z1348⟩,⟨(R u39 Z2031 39),Z6610,(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R u49 Z2895 49)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5045,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1453,(R (R Z5689 u56 56) u120 120),Z1453,Z1453⟩,⟨(R u44 Z2253 44),(R Z7080 u80 80),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3206⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3505,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u4 Z997 4),Z5208,(R u4 Z997 4),(R u4 Z997 4)⟩,⟨(R Z1632 u24 24),Z5935,(R Z1632 u24 24),(R Z1632 u24 24)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z7467 u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R Z352 u103 103),Z3739,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u88 Z1182 88),Z5418,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u109 Z1917 109),Z6372,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2676 u120 120) u124 124),Z7725,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z539,Z4938,Z539,Z539⟩,⟨Z1369,Z5566,Z1369,Z1369⟩,⟨(R u109 Z2122 109),Z6681,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2978⟩,⟨⟨Z722,Z5074,Z722,Z722⟩,⟨(R u93 Z1485 93),(R (R Z5722 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2317 109),Z7168,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3261⟩⟩,⟨⟨⟨Z194,Z3574,Z194,Z194⟩,⟨(R u88 Z1033 88),Z5268,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1755,Z6128,Z1755,Z1755⟩,⟨(R u49 Z2526 49),Z7495,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3800,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1266 29),Z5452,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1949,Z6440,Z1949,Z1949⟩,⟨Z2751,Z7783,Z2751,Z2751⟩⟩,⟨⟨Z561,Z4970,Z561,Z561⟩,⟨Z1396,Z5602,Z1396,Z1396⟩,⟨Z2181,Z6900,Z2181,Z2181⟩,(R Z3021 u60 60)⟩,⟨⟨Z780,Z5103,Z780,Z780⟩,⟨(R u29 Z1503 29),(R (R Z5758 u60 60) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2334 45),(R Z7303 u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R (R Z3316 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3405,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z924,Z5146,Z924,Z924⟩,⟨(R u29 Z1555 29),(R (R Z5812 u56 56) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2386 45),(R Z7415 u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u72 Z276 72),Z3633,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u88 Z1122 88),(R (R Z5324 u60 60) u124 124),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u4 Z1822 4),Z6252,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u49 Z2578 49),Z7553,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z495,Z3877,Z495,Z495⟩,⟨Z1330,(R (R (R (R Z5503 u56 56) u60 60) u120 120) u124 124),Z1330,Z1330⟩,⟨(R u39 Z1984 39),Z6564,(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u39 Z2803 39)⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z5014,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨Z1425,Z5656,Z1425,Z1425⟩,⟨Z2233,Z7022,Z2233,Z2233⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3463,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z967,(R (R (R (R Z5187 u56 56) u60 60) u120 120) u124 124),Z967,Z967⟩,⟨(R u93 Z1593 93),(R (R Z5859 u56 56) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u44 Z2446 44),(R Z7449 u80 80),(R u44 Z2446 44),(R u44 Z2446 44)⟩⟩,⟨⟨Z300,Z3684,Z300,Z300⟩,⟨Z1165,(R (R Z5387 u60 60) u124 124),Z1165,Z1165⟩,⟨Z1847,(R Z6326 u80 80),Z1847,Z1847⟩,⟨(R u113 Z2616 113),Z7620,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z511,(R (R Z4917 u56 56) u120 120),Z511,Z511⟩,⟨Z1352,Z5533,Z1352,Z1352⟩,⟨(R u72 Z2069 72),Z6624,(R u72 Z2069 72),(R u72 Z2069 72)⟩,(R u113 Z2921 113)⟩,⟨⟨Z686,(R (R (R (R Z5051 u56 56) u60 60) u120 120) u124 124),Z686,Z686⟩,⟨(R Z1462 u124 124),(R (R Z5695 u60 60) u124 124),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R (R u44 Z2266 44) u60 60),Z7089,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3531,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1004,(R (R Z5231 u56 56) u120 120),Z1004,Z1004⟩,⟨(R Z1655 u80 80),Z6060,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z7478 u80 80),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z3759,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1190,(R (R Z5428 u60 60) u124 124),Z1190,Z1190⟩,⟨Z1928,Z6400,Z1928,Z1928⟩,⟨(R (R Z2680 u120 120) u124 124),Z7736,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z544,(R (R Z4949 u60 60) u124 124),Z544,Z544⟩,⟨Z1380,(R (R Z5573 u56 56) u120 120),Z1380,Z1380⟩,⟨Z2145,Z6688,Z2145,Z2145⟩,Z2990⟩,⟨⟨Z745,(R (R Z5084 u56 56) u120 120),Z745,Z745⟩,⟨(R u93 Z1489 93),Z5737,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2321 109),(R Z7193 u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3268⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3585,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1070 93),(R (R Z5281 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1760 u97 97),Z6160,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2530 49),Z7500,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z466,Z3842,Z466,Z466⟩,⟨(R u93 Z1287 93),(R (R Z5460 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1956,Z6500,Z1956,Z1956⟩,⟨(R Z2757 u56 56),Z7793,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z565,(R (R Z4976 u60 60) u124 124),Z565,Z565⟩,⟨Z1404,(R (R Z5613 u56 56) u120 120),Z1404,Z1404⟩,⟨(R Z2185 u108 108),(R Z6933 u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3041⟩,⟨⟨Z787,(R (R Z5111 u56 56) u120 120),Z787,Z787⟩,⟨(R u29 Z1507 29),(R (R Z5776 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2338 45),Z7323,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3417,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z931 u81 81),Z5159,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u29 Z1565 29),(R (R Z5839 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z7422 u80 80),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨Z283,Z3641,Z283,Z283⟩,⟨Z1131,(R (R Z5349 u60 60) u124 124),Z1131,Z1131⟩,⟨(R u44 (R u4 Z1827 4) 44),Z6276,(R u44 (R u4 Z1827 4) 44),(R u44 (R u4 Z1827 4) 44)⟩,⟨(R u49 Z2588 49),Z7559,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z499,Z3881,Z499,Z499⟩,⟨Z1337,(R (R Z5507 u60 60) u124 124),Z1337,Z1337⟩,⟨(R u39 Z1993 39),Z6580,(R u39 Z1993 39),(R u39 Z1993 39)⟩,Z2831⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),(R (R Z5025 u56 56) u120 120),(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R Z1438 u60 60),Z5666,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R Z2238 u108 108),Z7029,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3182⟩⟩,⟨⟨⟨Z88,Z3471,Z88,Z88⟩,⟨(R Z984 u81 81),(R (R Z5191 u60 60) u124 124),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1606,(R (R (R (R Z5863 u56 56) u60 60) u120 120) u124 124),Z1606,Z1606⟩,⟨Z2455,(R Z7455 u80 80),Z2455,Z2455⟩⟩,⟨⟨(R Z321 u8 8),Z3707,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1170 u24 24),(R (R Z5404 u56 56) u120 120),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1867 u68 68),(R Z6341 u80 80),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R (R Z2649 u56 56) u60 60),Z7628,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z522,Z4921,Z522,Z522⟩,⟨Z1356,(R (R Z5539 u60 60) u124 124),Z1356,Z1356⟩,⟨Z2083,Z6664,Z2083,Z2083⟩,(R u113 Z2934 113)⟩,⟨⟨Z695,(R (R Z5055 u60 60) u124 124),Z695,Z695⟩,⟨(R u29 Z1468 29),(R (R Z5704 u56 56) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2299 45),Z7128,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3235⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3539,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1017,Z5236,Z1017,Z1017⟩,⟨(R Z1734 u33 33),Z6082,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u113 Z2511 113),(R Z7484 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3765,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u88 (R u72 Z1233 72) 88),Z5437,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨Z1937,Z6420,Z1937,Z1937⟩,⟨(R u113 Z2713 113),Z7754,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z548,Z4959,Z548,Z548⟩,⟨Z1388,(R (R Z5582 u56 56) u120 120),Z1388,Z1388⟩,⟨(R u44 Z2152 44),Z6696,(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R Z2994 u124 124)⟩,⟨⟨Z767,Z5090,Z767,Z767⟩,⟨(R u93 Z1495 93),(R (R Z5743 u56 56) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2325 109),(R Z7201 u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3294⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3593,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1083 93),(R (R Z5295 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1765,Z6184,Z1765,Z1765⟩,⟨(R u113 Z2550 113),Z7517,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z475,Z3852,Z475,Z475⟩,⟨Z1307,Z5464,Z1307,Z1307⟩,⟨Z1962,Z6516,Z1962,Z1962⟩,⟨Z2777,Z7814,Z2777,Z2777⟩⟩,⟨⟨(R u4 Z570 4),Z4981,(R u4 Z570 4),(R u4 Z570 4)⟩,⟨Z1409,(R (R Z5621 u56 56) u120 120),Z1409,Z1409⟩,⟨Z2189,(R Z6938 u80 80),Z2189,Z2189⟩,Z3045⟩,⟨⟨Z796,Z5121,Z796,Z796⟩,⟨(R u93 Z1527 93),(R (R Z5785 u56 56) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2358 109),(R Z7398 u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3335⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33812 ok33812)
