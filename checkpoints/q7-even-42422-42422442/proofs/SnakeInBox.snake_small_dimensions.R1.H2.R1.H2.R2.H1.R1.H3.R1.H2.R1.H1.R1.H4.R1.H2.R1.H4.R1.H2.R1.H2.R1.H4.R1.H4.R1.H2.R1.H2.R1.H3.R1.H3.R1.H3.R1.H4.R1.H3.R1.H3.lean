import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s38242 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391789) (lf 1107962482066653196) (lf 57349)) (node (lf 59926672416781) (lf 864791188510081078) (lf 1062946276331159600) (lf 59926672416781)) (node (lf 1035945575395639430) (lf 9150593965840568942644) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257863) (lf 1130538758212337712) (lf 15638257863) (lf 15638257863))) (node (node (lf 7305658333200028598407) (lf 3473755) (lf 747678907909849108) (lf 7305658333200028598407)) (node (lf 12282405043) (lf 1135024764781297750) (lf 9076861042636729712710) (lf 12282405043)) (node (lf 15101206729) (lf 792718755695558664) (lf 15101206729) (lf 15101206729)) (node (lf 15906513073) (lf 138004682096728) (lf 15906513073) (lf 15906513073))) (node (node (lf 1237015) (lf 12080144436) (lf 7674737329858134196246) (lf 1237015)) (node (lf 9076653868811560468630) (lf 116559910174766) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287332425) (lf 882790748645785614) (lf 53332287332425) (lf 53332287332425)) (node (lf 136905775440087) (lf 8707601867903835865096) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 303139) (lf 1144003926154002462) (lf 1062939679261392932) (lf 303139)) (node (lf 16980091053) (lf 7822320292945868685340) (lf 16980091053) (lf 16980091053)) (node (lf 53332555800657) (lf 747687708499165220) (lf 53332555800657) (lf 53332555800657)) (node (lf 115457101795695841518534718) (lf 6493920523659648335884) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1335435) (lf 3522875) (lf 7674584203072756809742) (lf 1335435)) (node (lf 130303739076749) (lf 900825489529700416) (lf 8707755016679445807160) (lf 130303739076749)) (node (lf 48933166948361) (lf 8265042170506912530496) (lf 48933166948361) (lf 48933166948361)) (node (lf 16712016073) (lf 1130537659237564472) (lf 16712016073) (lf 16712016073))) (node (node (lf 1946263563) (lf 3309929) (lf 8707745989688981749780) (lf 1946263563)) (node (lf 93091568025198314593337364) (lf 1135043458626453624) (lf 9076897090125446414440) (lf 93091568025198314593337364)) (node (lf 48933972254741) (lf 1071941932593037320) (lf 48933972254741) (lf 48933972254741)) (node (lf 16309182643) (lf 1108015261108060268) (lf 16309182643) (lf 16309182643))) (node (node (lf 118209782210711) (lf 14362001443) (lf 6494001601647080685604) (lf 118209782210711)) (node (lf 136902151184567) (lf 109963377180726) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827027) (lf 1130538755930636302) (lf 1827027) (lf 1827027)) (node (lf 2039929) (lf 8560081958509419560968) (lf 2039929) (lf 2039929))) (node (node (lf 1026915284114751620) (lf 1008900880973979692) (lf 7231952430489609371686) (lf 1026915284114751620)) (node (lf 12953575583) (lf 9150395795362336374814) (lf 12953575583) (lf 12953575583)) (node (lf 1925349) (lf 1062939682415673380) (lf 1925349) (lf 1925349)) (node (lf 1729451534465302624) (lf 7231862344203410636812) (lf 1729451534465302624) (lf 1729451534465302624)))) (node (node (node (lf 9463472261) (lf 3260743) (lf 7231952417295469838350) (lf 9463472261)) (node (lf 91276186993368266130636814) (lf 1144019869408149568) (lf 8707755023276515573828) (lf 91276186993368266130636814)) (node (lf 128107132035209) (lf 8265105225299742343240) (lf 128107132035209) (lf 128107132035209)) (node (lf 8389500973) (lf 1098986071620747332) (lf 8389500973) (lf 8389500973))) (node (node (lf 3154370575) (lf 3277175) (lf 6493992586751244533782) (lf 3154370575)) (node (lf 9002857884217955877012) (lf 117658213859356) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002017000365523092) (lf 828747552983023628) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664576181) (lf 8707493781512778776584) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1286299) (lf 17046683715) (lf 8707655926492527198244) (lf 1286299)) (node (lf 1548443) (lf 123158724870216) (lf 1548443) (lf 1548443)) (node (lf 8389369941) (lf 85222083985428) (lf 8389369941) (lf 8389369941)) (node (lf 8121032793) (lf 9076680864566774104072) (lf 8121032793) (lf 8121032793))) (node (node (lf 7046750245) (lf 954870335063883822) (lf 8560226090190170095654) (lf 7046750245)) (node (lf 12953526449) (lf 9371909846634584522782) (lf 12953526449) (lf 12953526449)) (node (lf 7852597349) (lf 936839992360697894) (lf 7852597349) (lf 7852597349)) (node (lf 3178761) (lf 6789194529629104635916) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1543626759) (lf 3473749) (lf 9076861011850404134926) (lf 1543626759)) (node (lf 8781505959783715618958) (lf 1008922875703066708) (lf 9076861041537218084932) (lf 8781505959783715618958)) (node (lf 1495254456089575436) (lf 9298276029010826690656) (lf 1495254456089575436) (lf 1495254456089575436)) (node (lf 13503584176538450182190) (lf 138002668650576) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1220629) (lf 3539327) (lf 7231916392896497319958) (lf 1220629)) (node (lf 135802102669491) (lf 139648580960286) (lf 135802102669491) (lf 135802102669491)) (node (lf 118211661586583) (lf 1130533258238197772) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 666607517547266056) (lf 2023543) (lf 2023543))) (node (node (lf 10551960982613777399830) (lf 810734798842003486) (lf 8560172045895129923620) (lf 10551960982613777399830)) (node (lf 4362575901) (lf 138555109113976) (lf 4362575901) (lf 4362575901)) (node (lf 778327) (lf 882790749182656534) (lf 778327) (lf 778327)) (node (lf 1007731) (lf 1098953083654438920) (lf 1007731) (lf 1007731))) (node (node (lf 7046897673) (lf 864790088998453300) (lf 9002839867066505691184) (lf 7046897673)) (node (lf 954873085387358340) (lf 9371810776238875213870) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16443547813) (lf 1130511270421233712) (lf 16443547813) (lf 16443547813)) (node (lf 3440925) (lf 9002839847275296391180) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 548883) (lf 3506479) (lf 9076861010750892507148) (lf 548883)) (node (lf 90673421238059478307651596) (lf 963877534855512118) (lf 9003056039848619868208) (lf 90673421238059478307651596)) (node (lf 57729259987013) (lf 8265006136212335362102) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 891813889544077368) (lf 16040911015) (lf 16040911015))) (node (node (lf 13490004101) (lf 3408225) (lf 7231916391796985692180) (lf 13490004101)) (node (lf 16308953267) (lf 1144031966183538774) (lf 1071971067906162768) (lf 16308953267)) (node (lf 7718232147) (lf 882790748243132424) (lf 7718232147) (lf 7718232147)) (node (lf 1071986469257216176) (lf 1062977065811017832) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 10256632915856606773254) (lf 12214362166) (lf 9002902903167637831702) (lf 10256632915856606773254)) (node (lf 66524279136309) (lf 138550143057966) (lf 66524279136309) (lf 66524279136309)) (node (lf 12691792317210438565960) (lf 1130517865209397262) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 140204310421687) (lf 7231871349203642138632) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1351843) (lf 878297596391964716) (lf 9076843009546522525732) (lf 1351843)) (node (lf 4362592311) (lf 6420241643651337650206) (lf 4362592311) (lf 4362592311)) (node (lf 15101305041) (lf 828752495148040219) (lf 15101305041) (lf 15101305041)) (node (lf 1148555359906676926) (lf 8707529812508821061644) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 7158066364012550996100) (lf 3440961) (lf 9002749776382260445198) (lf 7158066364012550996100)) (node (lf 8707655931444491223180) (lf 963875884313002048) (lf 8707800052675719594040) (lf 8707655931444491223180)) (node (lf 57729796874249) (lf 9298113881832055013440) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040960235) (lf 1130512371275055172) (lf 16040960235) (lf 16040960235))) (node (node (lf 95118293049477) (lf 3211631) (lf 8707754996888236507156) (lf 95118293049477)) (node (lf 134702322573477) (lf 1144052852273938467) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762089264516544363790356) (lf 1107970729612066824) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727597867093) (lf 1108016360619688046) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12416376981) (lf 15033172003) (lf 7674593222366639472676) (lf 12416376981)) (node (lf 16711622837) (lf 136351656640566) (lf 16711622837) (lf 16711622837)) (node (lf 1728715) (lf 747682760227078164) (lf 1728715) (lf 1728715)) (node (lf 8121147497) (lf 7305739390291907379208) (lf 8121147497) (lf 8121147497))) (node (node (lf 3691372583) (lf 1135001675037114412) (lf 8560118003799113007142) (lf 3691372583)) (node (lf 17114325175) (lf 7822239229252087496734) (lf 17114325175) (lf 17114325175)) (node (lf 1925351) (lf 1098968479434702884) (lf 1925351) (lf 1925351)) (node (lf 3195139) (lf 8560027917512914272268) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000375941) (lf 3375437) (lf 882783598196326414) (lf 10000375941)) (node (lf 105015240155303) (lf 954873085252239432) (lf 936856480538820676) (lf 105015240155303)) (node (lf 1044949476249747592) (lf 9298276015816687157320) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139104127639725) (lf 936857584546742342) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 86871016292486) (lf 3187075) (lf 7674584207470803320854) (lf 86871016292486)) (node (lf 34638441930775) (lf 139648446742556) (lf 34638441930775) (lf 34638441930775)) (node (lf 48934106587159) (lf 891797947766325260) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905641205973) (lf 5534662808028219293704) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1286173) (lf 819744752848519196) (lf 7231952429390097743908) (lf 1286173)) (node (lf 1564827) (lf 117661971955796) (lf 1564827) (lf 1564827)) (node (lf 8389369885) (lf 1062934734143586324) (lf 8389369885) (lf 8389369885)) (node (lf 136905775554793) (lf 8707754990291166740488) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3825524745) (lf 1116988376039227438) (lf 1107976775717814310) (lf 3825524745)) (node (lf 680003) (lf 7822230229749414133804) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 1044926383417786406) (lf 7315693637) (lf 7315693637)) (node (lf 3326217) (lf 792710506137124876) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764917767) (lf 3424599) (lf 6125057704176870785044) (lf 4764917767)) (node (lf 35737416622125) (lf 1117009263874179139) (lf 8781587036667273412678) (lf 35737416622125)) (node (lf 7449747471) (lf 698134917183275016) (lf 7449747471) (lf 7449747471)) (node (lf 16040911023) (lf 1130533262801600592) (lf 16040911023) (lf 16040911023))) (node (node (lf 10182981046450943836164) (lf 10469531676) (lf 9076590800270807924758) (lf 10182981046450943836164)) (node (lf 135802102669479) (lf 105564659515436) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553951430) (lf 1107970729880502284) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 69826975031351) (lf 7674521149379438624776) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14966579343) (lf 900806791725080606) (lf 891802892078989348) (lf 14966579343)) (node (lf 8389107765) (lf 7895981168451274506268) (lf 8389107765) (lf 8389107765)) (node (lf 778271) (lf 1130517865746268182) (lf 778271) (lf 778271)) (node (lf 2056427) (lf 9076842994153359736840) (lf 2056427) (lf 2056427))) (node (node (lf 11611234443) (lf 954870335466537012) (lf 882802289893998640) (lf 11611234443)) (node (lf 1630279) (lf 9298122879135705120814) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 1130517867491098672) (lf 7449944167) (lf 7449944167)) (node (lf 3359007) (lf 8707745985290935238668) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 6124994650483552600078) (lf 1204357)) (node (lf 95119232770189) (lf 1116992774085738550) (lf 882806687940509752) (lf 95119232770189)) (node (lf 44535120453641) (lf 9150485880549023481910) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908841) (lf 101165472350264) (lf 1908841) (lf 1908841))) (node (node (lf 2885804043) (lf 3539297) (lf 7674674278363839266836) (lf 2885804043)) (node (lf 64324987412517) (lf 1135030262339436640) (lf 1062977062656868440) (lf 64324987412517)) (node (lf 14295916691) (lf 936833943771676680) (lf 14295916691) (lf 14295916691)) (node (lf 1990771) (lf 1099005862830047336) (lf 1990771) (lf 1990771))) (node (node (lf 14429642899) (lf 12885450816) (lf 1062931982679998486) (lf 14429642899)) (node (lf 4362543157) (lf 109963242962996) (lf 4362543157) (lf 4362543157)) (node (lf 12691900407449987481672) (lf 1044920335231418382) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 140204310192311) (lf 8560036922513145774088) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1351717) (lf 819749701120606252) (lf 7231916401692590342182) (lf 1351717)) (node (lf 4228309039) (lf 9297933719155262193694) (lf 4228309039) (lf 4228309039)) (node (lf 942181) (lf 891802896575283236) (lf 942181) (lf 942181)) (node (lf 8523849793) (lf 6493929530858903093260) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 2483101701) (lf 3178821) (lf 7231871352502177021966) (lf 2483101701)) (node (lf 1433647) (lf 1008911876090257472) (lf 1098979471933505592) (lf 1433647)) (node (lf 128106595147973) (lf 9371954901322555981888) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943787) (lf 107760394633284) (lf 16040943787) (lf 16040943787))) (node (node (lf 94568470126730) (lf 3482023) (lf 1044916484390453268) (lf 94568470126730)) (node (lf 134702591025301) (lf 86871887822876) (lf 134702591025301) (lf 134702591025301)) (node (lf 117112149942421) (lf 698139315498287116) (lf 117112149942421) (lf 117112149942421)) (node (lf 112434676557187077582389332) (lf 5460866824533992112136) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1220745) (lf 16643981347) (lf 9002758795676143108132) (lf 1220745)) (node (lf 516139) (lf 116561118134336) (lf 516139) (lf 516139)) (node (lf 1663131) (lf 828747553519894548) (lf 1663131) (lf 1663131)) (node (lf 66528440295481) (lf 8707691939896383438856) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 819750800901554310) (lf 810743601377476654) (lf 882796792335859750) (lf 819750800901554310)) (node (lf 9371810785588483047582) (lf 7379562407478526738462) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1990891) (lf 1130500274633703462) (lf 1990891) (lf 1990891)) (node (lf 3293443) (lf 6494001588452941152268) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221666949) (lf 3539277) (lf 891790797451083790) (lf 13221666949)) (node (lf 96218744414351) (lf 1135017065582231619) (lf 1044942872669519940) (lf 96218744414351)) (node (lf 7315529797) (lf 9150593983432754987092) (lf 7315529797) (lf 7315529797)) (node (lf 139104127590573) (lf 1044943975603830854) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 783713206178758790) (lf 3416479) (lf 6494001593950499291158) (lf 783713206178758790)) (node (lf 65424633159703) (lf 100066161770526) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426781003847) (lf 85221547114508) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664461493) (lf 7231763262812585050120) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10537312397) (lf 963856087935901724) (lf 8560118002699601379364) (lf 10537312397)) (node (lf 2056371) (lf 139652204838996) (lf 2056371) (lf 2056371)) (node (lf 16980353237) (lf 1107970730417373204) (lf 16980353237) (lf 16980353237)) (node (lf 136905708437736) (lf 936823495189987336) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 3288637449) (lf 1135002771931029550) (lf 9076861025044543668262) (lf 3288637449)) (node (lf 1728707) (lf 7896161321232462676012) (lf 1728707) (lf 1728707)) (node (lf 15906709733) (lf 1071947981182058534) (lf 15906709733) (lf 15906709733)) (node (lf 3277077) (lf 9002803818478277361676) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208302727) (lf 3211609) (lf 7305649324896429572116) (lf 11208302727)) (node (lf 11879702701) (lf 1135023667417153620) (lf 1062958370959065158) (lf 11879702701)) (node (lf 1504262754990161934) (lf 698139315229851656) (lf 1504262754990161934) (lf 1504262754990161934)) (node (lf 16040960233) (lf 1130537660848177232) (lf 16040960233) (lf 16040960233))) (node (node (lf 117110136283283) (lf 13087522846) (lf 8560117995003019984918) (lf 117110136283283)) (node (lf 105015642742935) (lf 123156845821996) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108007568553853078) (lf 738675560569667598) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 113039213253971785714155574) (lf 6125057697579801018376) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 1581215) (lf 963857187447791646) (lf 9076689887159191650340) (lf 1581215)) (node (lf 12953559221) (lf 7822203199355556839452) (lf 12953559221) (lf 12953559221)) (node (lf 15101321375) (lf 1130531059885998102) (lf 15101321375) (lf 15101321375)) (node (lf 139104664527037) (lf 6051171644292049518604) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 15771984011) (lf 1116991671687995444) (lf 9076680886557006659632) (lf 15771984011)) (node (lf 98531217821732469624815622) (lf 7379562419573154644020) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986864231) (lf 1130531061630828592) (lf 7986864231) (lf 7986864231)) (node (lf 3490079) (lf 8560181039900245147660) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204359) (lf 3359035) (lf 6493992582353198022670) (lf 1204359)) (node (lf 130304007577765) (lf 1135007169977540662) (lf 9076680890955053170744) (lf 130304007577765)) (node (lf 48933703852101) (lf 9298167919530025418806) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638257865) (lf 1062950677531951160) (lf 15638257865) (lf 15638257865))) (node (node (lf 13624270987) (lf 3342691) (lf 7305793440084505690132) (lf 13624270987)) (node (lf 33538661720085) (lf 1144037459110920259) (lf 1099008059235991640) (lf 33538661720085)) (node (lf 1744981) (lf 1044920334828765192) (lf 1744981) (lf 1744981)) (node (lf 16443662547) (lf 1071986464089030764) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429905047) (lf 13423370312) (lf 8707908120375079010326) (lf 14429905047)) (node (lf 106115288719541) (lf 136351522422836) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810643) (lf 1071941932995690510) (lf 1810643) (lf 1810643)) (node (lf 9372063017957968232630) (lf 7231916385199915925512) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 99517413499013) (lf 954857684640227372) (lf 8560081975002093977638) (lf 99517413499013)) (node (lf 8523341871) (lf 9297942726354516951070) (lf 8523341871) (lf 8523341871)) (node (lf 942187) (lf 1130517866685792292) (lf 942187) (lf 942187)) (node (lf 8389599329) (lf 8559964867118130970636) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 4630618117) (lf 3293509) (lf 7231916388498450808846) (lf 4630618117)) (node (lf 61026184060943) (lf 1116999922857476160) (lf 9076861034940148318264) (lf 61026184060943)) (node (lf 128106595147913) (lf 7896161336625625464904) (lf 128106595147913) (lf 128106595147913)) (node (lf 8389501035) (lf 1062957274601717828) (lf 8389501035) (lf 8389501035))) (node (node (lf 25840603750411) (lf 3309941) (lf 8707908119275567382548) (lf 25840603750411)) (node (lf 6936804533563976614036) (lf 100066027552796) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098999269653364932) (lf 747682759690207244) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104933028083) (lf 7231754255613330292744) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 101165137297544) (lf 16912769148) (lf 7305703376888051138596) (lf 101165137297544)) (node (lf 94905178124558540946620442) (lf 138551351017536) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 794717) (lf 891797948303196180) (lf 794717) (lf 794717)) (node (lf 8121131065) (lf 8560172030501967134728) (lf 8121131065) (lf 8121131065))) (node (node (lf 8486322024707295297670) (lf 864786790463569966) (lf 891803991590617126) (lf 8486322024707295297670)) (node (lf 12953575609) (lf 9298023791147809767454) (lf 12953575609) (lf 12953575609)) (node (lf 1990819) (lf 1130511269750145062) (lf 1990819) (lf 1990819)) (node (lf 3449251) (lf 747674509863337996) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1006706695) (lf 3539279) (lf 1044913185855569934) (lf 1006706695)) (node (lf 7010555477762724118670) (lf 963886874261880867) (lf 1107993268392230980) (lf 7010555477762724118670)) (node (lf 7315431437) (lf 9372081013107238862932) (lf 7315431437) (lf 7315431437)) (node (lf 7449960495) (lf 1130533262130511942) (lf 7449960495) (lf 7449960495))) (node (node (lf 5570224147) (lf 3383707) (lf 747680007421476886) (lf 5570224147)) (node (lf 93696104703966975552176150) (lf 117658348077086) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103366625961301253300994070) (lf 1044920335097200652) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9298276040563618382004) (lf 8707502788712033533960) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1302559) (lf 774708756708950046) (lf 9076626836764408348708) (lf 1302559)) (node (lf 9224227824150015983770) (lf 139652339056726) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510338135) (lf 792718756635082774) (lf 6510338135) (lf 6510338135)) (node (lf 136905708339384) (lf 9076734907762302648328) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 7046733833) (lf 1144021519413788718) (lf 7674674293757002055728) (lf 7046733833)) (node (lf 97926681115941660810297348) (lf 8264961095818015064110) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443613413) (lf 1130538757541249062) (lf 16443613413) (lf 16443613413)) (node (lf 3293463) (lf 7674674273965792755724) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13355835527) (lf 3342681) (lf 8707601874500905631764) (lf 13355835527)) (node (lf 1466419) (lf 1008923977362178134) (lf 8707908146763358076998) (lf 1466419)) (node (lf 663625) (lf 738675560167014408) (lf 663625) (lf 663625)) (node (lf 16040927409) (lf 138004279394392) (lf 16040927409) (lf 16040927409))) (node (node (lf 14295408773) (lf 11678277678) (lf 8560172038198548529174) (lf 14295408773)) (node (lf 9076653869361651925158) (lf 98967723868206) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426882133) (lf 792718756098211854) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905775538359) (lf 7305649318299359805448) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1843357) (lf 1116979577060089886) (lf 8781587017975575740452) (lf 1843357)) (node (lf 12685058221) (lf 7822230220953321111580) (lf 12685058221) (lf 12685058221)) (node (lf 1144037465621446814) (lf 1098963531296833558) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 1139548160517701820) (lf 639588118806249484) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 59926672416811) (lf 1144013272338382900) (lf 8707755012281399296048) (lf 59926672416811)) (node (lf 1035945575462789314) (lf 9371846808334429126708) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986798631) (lf 1130534360165761072) (lf 7986798631) (lf 7986798631)) (node (lf 3162407) (lf 1044912086343942156) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155653) (lf 3457325) (lf 8707908114877520871436) (lf 155653)) (node (lf 59926403915789) (lf 954863187500105782) (lf 1071953475720118320) (lf 59926403915789)) (node (lf 1646665) (lf 9298167918430513791028) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 882806692436803640) (lf 15638257831) (lf 15638257831))) (node (node (lf 1122313) (lf 3539291) (lf 8560036929110215540756) (lf 1122313)) (node (lf 12148170899) (lf 1135024762163740739) (lf 9076897071433748742214) (lf 12148170899)) (node (lf 15034097864) (lf 1130500272620437512) (lf 15034097864) (lf 15034097864)) (node (lf 15638077617) (lf 134150821412952) (lf 15638077617) (lf 15638077617))) (node (node (lf 30238650327059) (lf 13087703092) (lf 891795195497594902) (lf 30238650327059)) (node (lf 1515577) (lf 117659421818926) (lf 1515577) (lf 1515577)) (node (lf 66526963769429) (lf 1130511268139532302) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905775440055) (lf 9002749773083725561864) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 319523) (lf 1144001175226966046) (lf 1107975676206186532) (lf 319523)) (node (lf 16980091037) (lf 9371846795140289593372) (lf 16980091037) (lf 16980091037)) (node (lf 6510288977) (lf 1130494776941264932) (lf 6510288977) (lf 6510288977)) (node (lf 1148555360443678942) (lf 7231790286609372577804) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1597579) (lf 3350935) (lf 738668410120208398) (lf 1597579)) (node (lf 130304812884109) (lf 900827140743299136) (lf 9076689898154307928120) (lf 130304812884109)) (node (lf 57729259970569) (lf 9371846814931498893376) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117020816129425608) (lf 1130538758749208632) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1946263557) (lf 3244397) (lf 8781532965983954173972) (lf 1946263557)) (node (lf 93091568025196665124454420) (lf 1144050655733727352) (lf 9076870070726705397868) (lf 93091568025196665124454420)) (node (lf 64327403610133) (lf 1130534357481406472) (lf 64327403610133) (lf 64327403610133)) (node (lf 9224480056519836713138) (lf 1130538762238869612) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7896026205551422750854) (lf 14362632278) (lf 6789149506826970382372) (lf 7896026205551422750854)) (node (lf 16711622839) (lf 116560447045686) (lf 16711622839) (lf 16711622839)) (node (lf 1827019) (lf 698140415546802196) (lf 1827019) (lf 1827019)) (node (lf 8121147509) (lf 8707655911099364409352) (lf 8121147509) (lf 8121147509))) (node (node (lf 1026919682161262724) (lf 1116987276527599660) (lf 7305739406784581795878) (lf 1026919682161262724)) (node (lf 17114341567) (lf 9297969747952281223198) (lf 17114341567) (lf 17114341567)) (node (lf 1990885) (lf 1130533259848810532) (lf 1990885) (lf 1990885)) (node (lf 1729451534465302592) (lf 7305649320498383061004) (lf 1729451534465302592) (lf 1729451534465302592)))) (node (node (node (lf 10000343173) (lf 3293511) (lf 828740402667782158) (lf 10000343173)) (node (lf 91277957943850287122169894) (lf 1144019866924638272) (lf 8781541999571487998020) (lf 91277957943850287122169894)) (node (lf 1044949476249747652) (lf 9150548940839411433544) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 13429788191944845590572) (lf 1130537660042870852) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9961448981879698046982) (lf 3309943) (lf 6789140491931134230550) (lf 9961448981879698046982)) (node (lf 9002857885867424645268) (lf 123155772080156) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098999269653250196) (lf 1130504670935449612) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139104933028069) (lf 8781280757807751200776) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1302683) (lf 17047249022) (lf 8781442902787499622436) (lf 1302683)) (node (lf 2056381) (lf 136352864600136) (lf 2056381) (lf 2056381)) (node (lf 6241820701) (lf 137998642118676) (lf 6241820701) (lf 6241820701)) (node (lf 8121032761) (lf 7674737322161552801800) (lf 8121032761) (lf 8121032761))) (node (node (lf 3825606695) (lf 1008901984982138926) (lf 1044926379995103270) (lf 3825606695)) (node (lf 869299194305118384) (lf 9298167906335885885470) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047258181) (lf 1130517866820010022) (lf 7047258181) (lf 7047258181)) (node (lf 3211529) (lf 7231916387398939181068) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617368583) (lf 3539285) (lf 6493929535256949604372) (lf 2617368583)) (node (lf 8781505959233624260750) (lf 1008922871206674499) (lf 936857580050448454) (lf 8781505959233624260750)) (node (lf 1495254456089477132) (lf 9372063005305799114848) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 17114718443) (lf 1044949473161969744) (lf 17114718443) (lf 17114718443))) (node (node (lf 29139004465171) (lf 3178881) (lf 7305703369191469744150) (lf 29139004465171)) (node (lf 105015777091751) (lf 95669054717996) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804116164759) (lf 1130534357749841932) (lf 135804116164759) (lf 135804116164759)) (node (lf 69827109511255) (lf 8559955857719852957704) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10551960982613777399822) (lf 819744752982736926) (lf 8707745998485074772004) (lf 10551960982613777399822)) (node (lf 8389140541) (lf 139654620758136) (lf 8389140541) (lf 8389140541)) (node (lf 8523604055) (lf 1130511268676403222) (lf 8523604055) (lf 8523604055)) (node (lf 2072827) (lf 1107960283043397640) (lf 2072827) (lf 2072827))) (node (node (lf 1400875) (lf 900827139937992756) (lf 9076626843361478115376) (lf 1400875)) (node (lf 1026930679425286276) (lf 7822320302841473335342) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15369543845) (lf 891809493645049904) (lf 15369543845) (lf 15369543845)) (node (lf 3473693) (lf 7305793435686459179020) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391797) (lf 6051198666989325418510) (lf 77978150488493595035746308)) (node (lf 90673421238057828838834188) (lf 1008906383028650038) (lf 9076861030542101807152) (lf 90673421238057828838834188)) (node (lf 40136939708425) (lf 9150449851752004452406) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781959) (lf 1130512370469748792) (lf 16577781959) (lf 16577781959))) (node (node (lf 109960357789828) (lf 3473761) (lf 7305703368091958116372) (lf 109960357789828)) (node (lf 8929043885775664726162) (lf 1117015863829921888) (lf 1098992666073038928) (lf 8929043885775664726162)) (node (lf 5839151123) (lf 1130511267736879112) (lf 5839151123) (lf 5839151123)) (node (lf 130857723101360) (lf 1130533264412213352) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 10256777031044682629126) (lf 13087719478) (lf 936831191771381782) (lf 10256777031044682629126)) (node (lf 4362543159) (lf 139649654702126) (lf 4362543159) (lf 4362543159)) (node (lf 12691900407449987498068) (lf 85221681332238) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 135805995245751) (lf 7305658325498614562824) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1368227) (lf 810742501865848876) (lf 9076861023945032040484) (lf 1368227)) (node (lf 4362592303) (lf 7084324430306089467934) (lf 4362592303) (lf 4362592303)) (node (lf 123709958095056) (lf 828752501791981604) (lf 123709958095056) (lf 123709958095056)) (node (lf 9408965512754617893054) (lf 8781316788803793485836) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1089541) (lf 3506497) (lf 9076536752677232869390) (lf 1089541)) (node (lf 8707709976289488486540) (lf 963875879145463872) (lf 1044936275599753272) (lf 8707709976289488486540)) (node (lf 57730333745161) (lf 9150548936441364922432) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726091) (lf 936856485035114564) (lf 15906726091) (lf 15906726091))) (node (node (lf 774704907278172292) (lf 3285391) (lf 8560226080294565445652) (lf 774704907278172292)) (node (lf 103916265447589) (lf 1144052854756982908) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762974726248130400632852) (lf 1130538755527983112) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727597867061) (lf 1130538762373087342) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1237129) (lf 15033720928) (lf 747687704002871332) (lf 1237129)) (node (lf 16711688377) (lf 138550679928886) (lf 16711688377) (lf 16711688377)) (node (lf 2056403) (lf 1130494775867523092) (lf 2056403) (lf 2056403)) (node (lf 8121147481) (lf 7674674271766769500168) (lf 8121147481) (lf 8121147481))) (node (node (lf 3154436103) (lf 1144008874291871788) (lf 8707691956389057855526) (lf 3154436103)) (node (lf 12819226783) (lf 8264961087021922041886) (lf 12819226783) (lf 12819226783)) (node (lf 1990887) (lf 1107975678689460260) (lf 1990887) (lf 1990887)) (node (lf 3219847) (lf 8707601870102859120652) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074117765) (lf 3391821) (lf 8560172033800502018062) (lf 11074117765)) (node (lf 97318524477583) (lf 963880277192015939) (lf 8560226106682844512324) (lf 97318524477583)) (node (lf 1044949476249731208) (lf 9372062992111659581512) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16980484325) (lf 1130517868967493702) (lf 16980484325) (lf 16980484325))) (node (node (lf 95667109314694) (lf 3219847) (lf 738672808166719510) (lf 95667109314694)) (node (lf 31339772698647) (lf 94568603549726) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254343) (lf 1130512367516958732) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905641205941) (lf 6051171642093026263048) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10478164998020038606868) (lf 864780749122306076) (lf 7305739405685070168100) (lf 10478164998020038606868)) (node (lf 2056383) (lf 123159530176596) (lf 2056383) (lf 2056383)) (node (lf 15101305045) (lf 1130533258775068692) (lf 15101305045) (lf 15101305045)) (node (lf 136905775554745) (lf 8781541966586139164680) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 7046897703) (lf 1116988373153112110) (lf 8707908129171172032550) (lf 7046897703)) (node (lf 1614019) (lf 7896017206044386557996) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 1130531060959739942) (lf 7852564549) (lf 7852564549)) (node (lf 3211535) (lf 8560081960708442816524) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4765048839) (lf 3490135) (lf 6493992585651732906004) (lf 4765048839)) (node (lf 4362477615) (lf 1117009268907638868) (lf 9002947965552190685254) (lf 4362477615)) (node (lf 7449665551) (lf 1130480481410842632) (lf 7449665551) (lf 7449665551)) (node (lf 17114718383) (lf 1071971070926241872) (lf 17114718383) (lf 17114718383))) (node (node (lf 10182981059645083369476) (lf 13087506460) (lf 7231952421693516349462) (lf 10182981059645083369476)) (node (lf 135802102669463) (lf 109962706092076) (lf 135802102669463) (lf 135802102669463)) (node (lf 999917328870719638) (lf 698139315632504846) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 113039213253971786519593046) (lf 675614716802023432) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 8191210140077751713934) (lf 954852741804097566) (lf 8560181053094384680996) (lf 8191210140077751713934)) (node (lf 4094009373) (lf 9150359765465805717532) (lf 4094009373) (lf 4094009373)) (node (lf 8523603999) (lf 85222218203158) (lf 8523603999) (lf 8523603999)) (node (lf 2072701) (lf 8781713103371979554824) (lf 2072701) (lf 2072701))) (node (node (lf 15772000427) (lf 963869282075697204) (lf 8560172052492199690288) (lf 15772000427)) (node (lf 5839069255) (lf 9372080992216517935150) (lf 5839069255) (lf 5839069255)) (node (lf 7986815079) (lf 96767425839152) (lf 7986815079) (lf 7986815079)) (node (lf 3408159) (lf 8781532961585907662860) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335429) (lf 3408183) (lf 6493929531958414721038) (lf 1335429)) (node (lf 130303739125901) (lf 1116992771199623222) (lf 8560172056890246201400) (lf 130303739125901)) (node (lf 57730333745223) (lf 9150539923744552026166) (lf 57730333745223) (lf 57730333745223)) (node (lf 8121032777) (lf 138001058037816) (lf 8121032777) (lf 8121032777))) (node (node (lf 9597722763) (lf 3162467) (lf 828743701202665492) (lf 9597722763)) (node (lf 31339638464533) (lf 1135030259721961539) (lf 1099005860212703320) (lf 31339638464533)) (node (lf 16309215443) (lf 1130517864806744072) (lf 16309215443) (lf 16309215443)) (node (lf 7986913395) (lf 1130537662458789992) (lf 7986913395) (lf 7986913395))) (node (node (lf 12282224791) (lf 13087801408) (lf 1071939182068957206) (lf 12282224791)) (node (lf 66524816023605) (lf 116560312827956) (lf 66524816023605) (lf 66524816023605)) (node (lf 1007699) (lf 1130531059349127182) (lf 1007699) (lf 1007699)) (node (lf 135805189939383) (lf 8707610875103090622472) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 3557138469) (lf 864785697394393132) (lf 7305703377987562766374) (lf 3557138469)) (node (lf 4228309023) (lf 7084333437505344225310) (lf 4228309023) (lf 4228309023)) (node (lf 827459) (lf 891802894427799588) (lf 827459) (lf 827459)) (node (lf 8523817057) (lf 6789077436038792790028) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 4630585349) (lf 3195205) (lf 7674593210272011567118) (lf 4630585349)) (node (lf 26941189349415) (lf 1008913531800387648) (lf 1107986671322464312) (lf 26941189349415)) (node (lf 110514274869385) (lf 9298276011418640646208) (lf 110514274869385) (lf 110514274869385)) (node (lf 15772246187) (lf 138001863344196) (lf 15772246187) (lf 15772246187))) (node (node (lf 774704907278172292) (lf 3359091) (lf 1062930883168370708) (lf 774704907278172292)) (node (lf 103915996881045) (lf 94568469331996) (lf 103915996881045) (lf 103915996881045)) (node (lf 134705007206597) (lf 666609718919331852) (lf 134705007206597) (lf 134705007206597)) (node (lf 112434676557187077582258228) (lf 5534653800828964536328) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1515669) (lf 16644333688) (lf 9076545771971115532324) (lf 1515669)) (node (lf 1007679) (lf 117660629778496) (lf 1007679) (lf 1007679)) (node (lf 9224371956932425629850) (lf 1130504671472320532) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 66528440164409) (lf 7305793433487435923464) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 1035927981531652258) (lf 810743594935025710) (lf 8560172046994641551398) (lf 1035927981531652258)) (node (lf 1581121) (lf 7822284265248361283614) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 828753601303609382) (lf 1925315) (lf 1925315)) (node (lf 3318163) (lf 7231871351402665394188) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221798021) (lf 3359055) (lf 8560181040999756775438) (lf 13221798021)) (node (lf 131403384971431) (lf 1135017070347386952) (lf 1062957271447437380) (lf 131403384971431)) (node (lf 5436383245) (lf 9298167936022699835476) (lf 5436383245) (lf 5436383245)) (node (lf 1135037413930598572) (lf 1044943973456347206) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1204243) (lf 3506557) (lf 6789149499130388987926) (lf 1204243)) (node (lf 93694038668630720082395158) (lf 105563719991326) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426781003799) (lf 76974069055500) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664330421) (lf 7305550239107557474312) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12684861581) (lf 1116999920441557020) (lf 8707691955289546227748) (lf 12684861581)) (node (lf 1400987) (lf 123159664394326) (lf 1400987) (lf 1400987)) (node (lf 14832803997) (lf 738675561106538518) (lf 14832803997) (lf 14832803997)) (node (lf 1121531563521933496) (lf 8560226073697495678984) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 7046832165) (lf 1135014320159031342) (lf 9076897053841562697766) (lf 7046832165)) (node (lf 1613893) (lf 7084369475098456277038) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 1130534359494672422) (lf 16443580645) (lf 16443580645)) (node (lf 3162391) (lf 9076590794773249785868) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13355786375) (lf 3227993) (lf 7674584206371291693076) (lf 13355786375)) (node (lf 12953460911) (lf 1144030864524427348) (lf 1071965570348023878) (lf 12953460911)) (node (lf 12322920488879407022094) (lf 1130484879457419272) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 16040960209) (lf 1107999867945271376) (lf 16040960209) (lf 16040960209))) (node (node (lf 10537312389) (lf 11544059948) (lf 9076626829067826954262) (lf 10537312389)) (node (lf 135802505322663) (lf 136350985551916) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798001593970114710) (lf 738668412469018638) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113039213249465437307715638) (lf 6493992579054663139336) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 1843359) (lf 963877533244899358) (lf 936838888352776228) (lf 1843359)) (node (lf 12953559213) (lf 7895990175650529263644) (lf 12953559213) (lf 12953559213)) (node (lf 17114587351) (lf 1062934734277804054) (lf 17114587351) (lf 17114587351)) (node (lf 1139548161054703836) (lf 6124958620587021942796) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 8633859947400709554314) (lf 1116999922052169780) (lf 7674737344151785357360) (lf 8633859947400709554314)) (node (lf 127008023060679) (lf 8265006135112823734324) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927751) (lf 1062946279485440048) (lf 7449927751) (lf 7449927751)) (node (lf 3522847) (lf 8707754992490189996044) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335431) (lf 3391803) (lf 6789140487533087719438) (lf 1335431)) (node (lf 103915728511117) (lf 1144014371850010678) (lf 7674737348549831868472) (lf 103915728511117)) (node (lf 57729796874309) (lf 9298276005921082507318) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835915977) (lf 1130533261190987832) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7453250302387237781643) (lf 3178857) (lf 7674728321559367811092) (lf 7453250302387237781643)) (node (lf 64324987297813) (lf 1144037463741677664) (lf 1108015258624950360) (lf 64324987297813)) (node (lf 48933972369477) (lf 1130531058946473992) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443662515) (lf 1130534364192292972) (lf 16443662515) (lf 16443662515))) (node (node (lf 100615985488019) (lf 14228414548) (lf 9076843001849941131286) (lf 100615985488019)) (node (lf 12416639157) (lf 138550545711156) (lf 12416639157) (lf 12416639157)) (node (lf 1810635) (lf 1130534357884059662) (lf 1810635) (lf 1810635)) (node (lf 9150697582724241866934) (lf 7305703361494888349704) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 125906229502117) (lf 963864884028997667) (lf 8707655927592038826022) (lf 125906229502117)) (node (lf 8523341855) (lf 9371729702649489375262) (lf 8523341855) (lf 8523341855)) (node (lf 876611) (lf 90170356072484) (lf 876611) (lf 876611)) (node (lf 8389599297) (lf 6125057699778824273932) (lf 8389599297) (lf 8389599297)))) (node (node (node (lf 2483200005) (lf 3342661) (lf 792711605648752654) (lf 2483200005)) (node (lf 25841409253391) (lf 1135012670153392192) (lf 7674737355146901635140) (lf 25841409253391)) (node (lf 128107132035269) (lf 9150539933640156676168) (lf 128107132035269) (lf 128107132035269)) (node (lf 8389501029) (lf 1130533261996294212) (lf 8389501029) (lf 8389501029))) (node (node (lf 2080497675) (lf 3162487) (lf 9003074038853966594068) (lf 2080497675)) (node (lf 9002857885867424759972) (lf 105563585773596) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 990909030104334484) (lf 1130494775330652172) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905641320661) (lf 7305541231908302716936) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1269787) (lf 16912449603) (lf 7674638258362913259556) (lf 1269787)) (node (lf 1564861) (lf 139650862661696) (lf 1564861) (lf 1564861)) (node (lf 8389402717) (lf 1130512368053829652) (lf 8389402717) (lf 8389402717)) (node (lf 66528306077785) (lf 8707745983091911983112) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3288653861) (lf 900815587818102830) (lf 8560181054193896308774) (lf 3288653861)) (node (lf 12953575601) (lf 9150485867354883948574) (lf 12953575601) (lf 12953575601)) (node (lf 8929278100447367282850) (lf 891803996086911014) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3482023) (lf 8560036924712169029644) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1543577607) (lf 3375445) (lf 1062927584633487374) (lf 1543577607)) (node (lf 8781505959783715651750) (lf 963886879429279828) (lf 8707908145663846449220) (lf 8781505959783715651750)) (node (lf 1495254456089575492) (lf 9371954913417183887446) (lf 1495254456089575492) (lf 1495254456089575492)) (node (lf 69826438291503) (lf 1130534361642156102) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10134659219) (lf 3408255) (lf 8560036930209727168534) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 123155906297886) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151126) (lf 1044912087619141644) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9150688575524852891828) (lf 9076437670186895654920) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 34636696838159) (lf 878296495940796446) (lf 7305793448880598712356) (lf 34636696838159)) (node (lf 1548349) (lf 136354475212896) (lf 1548349) (lf 1548349)) (node (lf 794719) (lf 1130500273559961622) (lf 794719) (lf 794719)) (node (lf 136905574121656) (lf 1044909887320686600) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 3825606665) (lf 819754099167117364) (lf 828759094365454384) (lf 3825606665)) (node (lf 125908377215173) (lf 9297978763947629002798) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676933) (lf 828759098861748272) (lf 15906676933) (lf 15906676933)) (node (lf 3326231) (lf 828739303156154380) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11208417415) (lf 3359067) (lf 6494001592850987663380) (lf 11208417415)) (node (lf 3691421747) (lf 1117010366271782998) (lf 8781695123058330501190) (lf 3691421747)) (node (lf 794705) (lf 1130493675550572552) (lf 794705) (lf 794705)) (node (lf 16040730801) (lf 129752774836312) (lf 16040730801) (lf 16040730801))) (node (node (lf 14295670933) (lf 11677491246) (lf 8707745990788493377558) (lf 14295670933)) (node (lf 9076653869361651925142) (lf 100067235512366) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348809) (lf 1130500273023090702) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204444672231) (lf 7674584199774221926408) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 15101075613) (lf 1134996726899245086) (lf 9002947946860493013028) (lf 15101075613)) (node (lf 12685058205) (lf 7379562406379015110684) (lf 12685058205) (lf 12685058205)) (node (lf 1843297) (lf 1130537656955863062) (lf 1843297) (lf 1843297)) (node (lf 9335178535360133824700) (lf 8559928838321111941132) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 59926403964965) (lf 1144013269854871604) (lf 9076689893756261417008) (lf 59926403964965)) (node (lf 963880284776317062) (lf 8265096207105371308084) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 6912794663) (lf 1098975076504469552) (lf 6912794663) (lf 6912794663)) (node (lf 3211559) (lf 1062926485121859596) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 155655) (lf 3359023) (lf 8781695091172493295628) (lf 155655)) (node (lf 90671650296583557193433100) (lf 954863182198366262) (lf 1098975073886994480) (lf 90671650296583557193433100)) (node (lf 44535120453701) (lf 7379562420672666271798) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577847527) (lf 1130511270958104632) (lf 16577847527) (lf 16577847527))) (node (node (lf 1188989884648439812) (lf 3318163) (lf 8707610881700160389140) (lf 1188989884648439812)) (node (lf 16308936883) (lf 1144031961552699427) (lf 1044949469739286608) (lf 16308936883)) (node (lf 1728595) (lf 828747552714588168) (lf 1728595) (lf 1728595)) (node (lf 130857723298000) (lf 138005084799064) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 30238650327047) (lf 12214255651) (lf 8560181045397803286550) (lf 30238650327047)) (node (lf 35737953558581) (lf 123156980039726) (lf 35737953558581) (lf 35737953558581)) (node (lf 66526426865737) (lf 1130512367651176462) (lf 66526426865737) (lf 66526426865737)) (node (lf 136905775308983) (lf 6494001586253917896712) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 352291) (lf 1144021518340046878) (lf 8707908128071660404772) (lf 352291)) (node (lf 9298023808193998979228) (lf 9150539909450900865052) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 12986944728738600517712) (lf 792723704772952100) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1148555360443678910) (lf 666609716570521612) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1335443) (lf 3375425) (lf 8560027918612425900046) (lf 1335443)) (node (lf 6936768500368374268044) (lf 954868685058244672) (lf 936849883469054008) (lf 6936768500368374268044)) (node (lf 57730333810761) (lf 7896161332227578953792) (lf 57730333810761) (lf 57730333810761)) (node (lf 1925227) (lf 891820488761327684) (lf 1925227) (lf 1925227))) (node (node (lf 3020136461) (lf 3342701) (lf 891794095985967124) (lf 3020136461)) (node (lf 101716973740197) (lf 1144050653250650179) (lf 9076897092324469669996) (lf 101716973740197)) (node (lf 64327135043605) (lf 1098963530357309448) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 1099009161364930670) (lf 2007157) (lf 2007157))) (node (node (lf 1237141) (lf 14362001475) (lf 7231871364596804927524) (lf 1237141)) (node (lf 12953526453) (lf 117659958689846) (lf 12953526453) (lf 12953526453)) (node (lf 2056415) (lf 1130485979774369812) (lf 2056415) (lf 2056415)) (node (lf 66528440393833) (lf 9002803816279254106120) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 8412526040113556504708) (lf 1116987273641484332) (lf 7674674288259443916838) (lf 8412526040113556504708)) (node (lf 12819292335) (lf 7084369466302363254814) (lf 12819292335) (lf 12819292335)) (node (lf 1876163) (lf 1071946881670430756) (lf 1876163) (lf 1876163)) (node (lf 3162371) (lf 7674584201973245181964) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074084997) (lf 3342663) (lf 8560117990604973473806) (lf 11074084997)) (node (lf 91277957943850287122169870) (lf 1144021520621748288) (lf 9002902928456405270596) (lf 91277957943850287122169870)) (node (lf 936859236700815496) (lf 9150593976835685220424) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16980484331) (lf 1107993270875504708) (lf 16980484331) (lf 16980484331))) (node (node (lf 96217938911367) (lf 3342711) (lf 7231862349700968775702) (lf 96217938911367)) (node (lf 1499191) (lf 136349911810076) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 882790748511567884) (lf 1761367) (lf 1761367)) (node (lf 139104933028053) (lf 9002641686692668473352) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1269907) (lf 734173611149213724) (lf 9002803831672416895012) (lf 1269907)) (node (lf 1564851) (lf 138551887888456) (lf 1564851) (lf 1564851)) (node (lf 1024093) (lf 1044920335634071572) (lf 1024093) (lf 1024093)) (node (lf 8120901689) (lf 891787498916200456) (lf 8120901689) (lf 8120901689))) (node (node (lf 3288653833) (lf 1008901980485607470) (lf 1062940778773020710) (lf 3288653833)) (node (lf 565315) (lf 6715398563727063498796) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 91269867700262) (lf 7047258149) (lf 7047258149)) (node (lf 3260681) (lf 7305703363693911605260) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4764852231) (lf 3359063) (lf 7674521155976508391444) (lf 4764852231)) (node (lf 1450033) (lf 1008922877850550356) (lf 8560226107782356140102) (lf 1450033)) (node (lf 7449747527) (lf 9372081019704308629600) (lf 7449747527) (lf 7449747527)) (node (lf 16040943791) (lf 1130531063778312272) (lf 16040943791) (lf 16040943791))) (node (node (lf 29139004465157) (lf 3244417) (lf 792716003695263766) (lf 29139004465157)) (node (lf 135802505339063) (lf 98967589650476) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804653068487) (lf 1098963530625744908) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827109511223) (lf 7231799291609604079624) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 86441664369572064459407374) (lf 819741998096760862) (lf 8781532974780047196196) (lf 86441664369572064459407374)) (node (lf 4094074925) (lf 139654889193596) (lf 4094074925) (lf 4094074925)) (node (lf 6376054815) (lf 1130512368188047382) (lf 6376054815) (lf 6376054815)) (node (lf 2089211) (lf 8707908112678497615880) (lf 2089211) (lf 2089211))) (node (node (lf 3154485291) (lf 954862087988478004) (lf 7305793455477668479024) (lf 3154485291)) (node (lf 8412670170696942895236) (lf 7896107279136445759534) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003074085041038983332) (lf 1130512369932877872) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3490077) (lf 882782498684698636) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1106053) (lf 3424565) (lf 8707529813608332689422) (lf 1106053)) (node (lf 97318390292645) (lf 1008906378532118582) (lf 7305793459875714990136) (lf 97318390292645)) (node (lf 48933703852103) (lf 9371810780636921724982) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577781927) (lf 936849887965347896) (lf 16577781927) (lf 16577781927))) (node (node (lf 1138699) (lf 3490145) (lf 792714904183635988) (lf 1138699)) (node (lf 1482805) (lf 1117015860944044099) (lf 1107999865461997648) (lf 1482805)) (node (lf 14430150867) (lf 891797947497889800) (lf 14430150867) (lf 14430150867)) (node (lf 130857454665904) (lf 1071984265065775208) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 10256777044238822162438) (lf 12885426211) (lf 9076734915458884042774) (lf 10256777044238822162438)) (node (lf 66524816023607) (lf 100067638165556) (lf 66524816023607) (lf 66524816023607)) (node (lf 12691900403601495457864) (lf 78073580683278) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 140204310323415) (lf 7674593206973476683784) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1400995) (lf 810742495423397932) (lf 9076897052742051069988) (lf 1400995)) (node (lf 4362592287) (lf 7379472335485979164702) (lf 4362592287) (lf 4362592287)) (node (lf 843877) (lf 828752499644497956) (lf 843877) (lf 843877)) (node (lf 8523849849) (lf 6051207673089068548108) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 872488965) (lf 3522881) (lf 6494001589552452780046) (lf 872488965)) (node (lf 8707709974640019669132) (lf 963877535526600768) (lf 1062950674377670712) (lf 8707709974640019669132)) (node (lf 99135754527527676485861384) (lf 9150593972437638709312) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906726059) (lf 1130517868833275972) (lf 15906726059) (lf 15906726059))) (node (node (lf 85771370446980) (lf 3309935) (lf 8707800032884510294036) (lf 85771370446980)) (node (lf 101716973625493) (lf 1144052852273938499) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726246480931749908) (lf 698136016963354636) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 66528305913909) (lf 1130538762775740532) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1515671) (lf 15033172035) (lf 8560036937906308562980) (lf 1515671)) (node (lf 1116998273120780468) (lf 139650191573046) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1728667) (lf 792718756500865044) (lf 1728667) (lf 1728667)) (node (lf 8121147449) (lf 828737104132898824) (lf 8121147449) (lf 8121147449))) (node (node (lf 88859811120685952352403462) (lf 1144008871808360492) (lf 9076626837863919976486) (lf 88859811120685952352403462)) (node (lf 17114325167) (lf 9150404802561591132190) (lf 17114325167) (lf 17114325167)) (node (lf 1892547) (lf 1130538757407031332) (lf 1892547) (lf 1892547)) (node (lf 3260675) (lf 8781388846397831544844) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221601413) (lf 3440973) (lf 8781532962685419290638) (lf 13221601413)) (node (lf 131403519221927) (lf 963880284506996808) (lf 8707800059272789360708) (lf 131403519221927)) (node (lf 15772246155) (lf 9150548947436481200212) (lf 15772246155) (lf 15772246155)) (node (lf 15906676909) (lf 108862053744710) (lf 15906676909) (lf 15906676909))) (node (node (lf 95668115988618) (lf 3375485) (lf 8560027923010472411158) (lf 95668115988618)) (node (lf 65424767508519) (lf 95668115193886) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106488855) (lf 936833944040112140) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905641074869) (lf 6124958618387998687240) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10478164998020038606860) (lf 900827138327379996) (lf 7674674287159932289060) (lf 10478164998020038606860)) (node (lf 1466539) (lf 136353669906516) (lf 1466539) (lf 1466539)) (node (lf 16980386013) (lf 1098963531162615828) (lf 16980386013) (lf 16980386013)) (node (lf 136905775456441) (lf 9002902895471056437256) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 7046750217) (lf 1116999921649516590) (lf 9003056034351061729318) (lf 7046750217)) (node (lf 1630403) (lf 7822320301741961707564) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 1062940781927301158) (lf 7852564517) (lf 7852564517)) (node (lf 3178773) (lf 8707655913298387664908) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9597689991) (lf 3539287) (lf 6789140490831622602772) (lf 9597689991)) (node (lf 4362477613) (lf 1135023665269669972) (lf 9076734941847163109446) (lf 4362477613)) (node (lf 1504262754990161990) (lf 698136016694919176) (lf 1504262754990161990) (lf 1504262754990161990)) (node (lf 140203773485231) (lf 1130534362313244752) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10537312403) (lf 10940039198) (lf 7305739397988488773654) (lf 10537312403)) (node (lf 100617327796375) (lf 116559775957036) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568553951382) (lf 1130485979371716622) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 113039213253971786519461942) (lf 8559964864919107715080) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 1302685) (lf 954849988058832926) (lf 8707755005684329529380) (lf 1302685)) (node (lf 8389107757) (lf 6715398554930970476572) (lf 8389107757) (lf 8389107757)) (node (lf 15101321431) (lf 137998776336406) (lf 15101321431) (lf 15101321431)) (node (lf 8389566573) (lf 9076861008551869251592) (lf 8389566573) (lf 8389566573))) (node (node (lf 11745452171) (lf 1008905283517022260) (lf 8707746005082144538672) (lf 11745452171)) (node (lf 6912925767) (lf 7822239241346715402292) (lf 6912925767) (lf 6912925767)) (node (lf 7047274567) (lf 138000521166896) (lf 7047274567) (lf 7047274567)) (node (lf 3440927) (lf 9076680866765797359628) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 8781325797102559870990) (lf 1597573)) (node (lf 103915728511141) (lf 1116999922186387510) (lf 8707746009480191049784) (lf 103915728511141)) (node (lf 48933166964745) (lf 9150548930943806783542) (lf 48933166964745) (lf 48933166964745)) (node (lf 13282196222757368004680) (lf 1044936279022436408) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 11476770955) (lf 3195235) (lf 8560117993903508357140) (lf 11476770955)) (node (lf 64325255864357) (lf 1135030264486920288) (lf 1108013059601662040) (lf 64325255864357)) (node (lf 14430134419) (lf 85221278679048) (lf 14430134419) (lf 14430134419)) (node (lf 111830139851395719213236274) (lf 1108013062084804712) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 14429708439) (lf 13422362659) (lf 1098960780235833366) (lf 14429708439)) (node (lf 8120639541) (lf 117659824472116) (lf 8120639541) (lf 8120639541)) (node (lf 12765696389844770111514) (lf 1062934733740933134) (lf 12765696389844770111514) (lf 12765696389844770111514)) (node (lf 9372063017957968363734) (lf 9002758780282980319240) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 29140078338053) (lf 864785690951942188) (lf 7674638259462424887334) (lf 29140078338053)) (node (lf 8523341879) (lf 7379481342685233922078) (lf 8523341879) (lf 8523341879)) (node (lf 942183) (lf 1130512369127571492) (lf 942183) (lf 942183)) (node (lf 8523817025) (lf 7231799293808627335180) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 1409392645) (lf 3227973) (lf 747675609374965774) (lf 1409392645)) (node (lf 26941189316623) (lf 1116998271643877440) (lf 8707908139066776682552) (lf 26941189316623)) (node (lf 128107132035271) (lf 9372062987713613070400) (lf 128107132035271) (lf 128107132035271)) (node (lf 9224444023324234301610) (lf 1044942876092203076) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 94568470126724) (lf 3195253) (lf 1071938082557329428) (lf 94568470126724)) (node (lf 134702859460757) (lf 95667980976156) (lf 134702859460757) (lf 134702859460757)) (node (lf 121510330671253) (lf 1130484879725854732) (lf 121510330671253) (lf 121510330671253)) (node (lf 112434528969722038816768052) (lf 6124949611188743929864) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12416360585) (lf 16643981379) (lf 6789194542823244169252) (lf 12416360585)) (node (lf 417835) (lf 123158187999296) (lf 417835) (lf 417835)) (node (lf 1810525) (lf 882790749048438804) (lf 1810525) (lf 1810525)) (node (lf 8121131113) (lf 7674728314962298044424) (lf 8121131113) (lf 8121131113))) (node (node (lf 1035923583015338118) (lf 819750800632234030) (lf 8707745999584586399782) (lf 1035923583015338118)) (node (lf 4362543153) (lf 8265006123018195828766) (lf 4362543153) (lf 4362543153)) (node (lf 1925283) (lf 1130504672680280102) (lf 1925283) (lf 1925283)) (node (lf 3326211) (lf 7305658327697637818380) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7231862348606289805445) (lf 3408207) (lf 936826793724870670) (lf 7231862348606289805445)) (node (lf 105015105872015) (lf 1144024264971190339) (lf 1071964470836396100) (lf 105015105872015)) (node (lf 7315529741) (lf 9298276022413756923988) (lf 7315529741) (lf 7315529741)) (node (lf 1957999) (lf 1130531063107223622) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 3539325) (lf 7231871356900223533078) (lf 1543675923)) (node (lf 93696104730989123407855654) (lf 109961766567966) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426780905495) (lf 137998105247756) (lf 65426780905495) (lf 65426780905495)) (node (lf 9298276040563618513108) (lf 639585919782993928) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 103914386137229) (lf 1144003926019784732) (lf 8781478931584518651940) (lf 103914386137229)) (node (lf 2056363) (lf 136353804124246) (lf 2056363) (lf 2056363)) (node (lf 16980353181) (lf 747682760361295894) (lf 16980353181) (lf 16980353181)) (node (lf 136905708437688) (lf 8707800026287440527368) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 3825508361) (lf 1144009973803499566) (lf 7231952435987167510576) (lf 3825508361)) (node (lf 5704851525) (lf 7822239238048180518958) (lf 5704851525) (lf 5704851525)) (node (lf 15638241477) (lf 1098969578946330662) (lf 15638241477) (lf 15638241477)) (node (lf 3211543) (lf 7231952416195958210572) (lf 3211543) (lf 3211543)))) (node (node (node (lf 10134610055) (lf 3277145) (lf 738671708655091732) (lf 10134610055)) (node (lf 12953460909) (lf 1144030862041055299) (lf 1098987168514900038) (lf 12953460909)) (node (lf 1504262754990080014) (lf 698140414741495816) (lf 1504262754990080014) (lf 1504262754990080014)) (node (lf 16040960177) (lf 1130538760359821392) (lf 16040960177) (lf 16040960177))) (node (node (lf 12147990677) (lf 11543273516) (lf 7305793441184017317910) (lf 12147990677)) (node (lf 135801968320663) (lf 138550008840236) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348821) (lf 747682759824424974) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204444672243) (lf 6789140484234552836104) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 15101075615) (lf 1008893184392585246) (lf 8560226089090658467876) (lf 15101075615)) (node (lf 12953559197) (lf 9297942725255005323292) (lf 12953559197) (lf 12953559197)) (node (lf 14967038111) (lf 1130533258909286422) (lf 14967038111) (lf 14967038111)) (node (lf 1139548161054703804) (lf 6493893502061884063756) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1417261) (lf 1135006073083625524) (lf 891809489148756016) (lf 1417261)) (node (lf 118210990497927) (lf 7822320306140008218676) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449927719) (lf 1130533260654116912) (lf 7449927719) (lf 7449927719)) (node (lf 3195173) (lf 9076689873965052117004) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597575) (lf 3440955) (lf 7231862345302922264590) (lf 1597575)) (node (lf 130304007577741) (lf 1144014369366499382) (lf 891813887195267128) (lf 130304007577741)) (node (lf 44535120437257) (lf 9372062982216054931510) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712016101) (lf 1071957876786708536) (lf 16712016101) (lf 16712016101))) (node (node (lf 1155085) (lf 3211625) (lf 882786896731209748) (lf 1155085)) (node (lf 93089501971846011145191444) (lf 1135043456478969976) (lf 1108019656671527000) (lf 93089501971846011145191444)) (node (lf 48933972369429) (lf 1062934733338279944) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577880275) (lf 1099008061853302892) (lf 16577880275) (lf 16577880275))) (node (node (lf 118209782145171) (lf 14227767363) (lf 9076861016248450646038) (lf 118209782145171)) (node (lf 136901614297269) (lf 139650057355316) (lf 136901614297269) (lf 136901614297269)) (node (lf 2056413) (lf 1098963530759962638) (lf 2056413) (lf 2056413)) (node (lf 9372063017957162926262) (lf 7674638242969750470664) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 810742502000967812) (lf 963864884029186092) (lf 9002803832771928522790) (lf 810742502000967812)) (node (lf 12953575607) (lf 7379508364282998194206) (lf 12953575607) (lf 12953575607)) (node (lf 106994141370981130044981282) (lf 1044925283906158628) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8389402689) (lf 6493992581253686394892) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 4630683653) (lf 3162439) (lf 8560081961807954444302) (lf 4630683653)) (node (lf 61026049810471) (lf 1135012667535679552) (lf 891820484265033796) (lf 61026049810471)) (node (lf 114912455598217) (lf 9298113886230101524552) (lf 114912455598217) (lf 114912455598217)) (node (lf 68726792429613) (lf 1071964473856475204) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 25840603750407) (lf 3211639) (lf 9076861015148939018260) (lf 25840603750407)) (node (lf 9002857885867424759956) (lf 109961632350236) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269653364884) (lf 792718755963994124) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905641320629) (lf 630578720528236552) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 237595) (lf 16913031292) (lf 792723700276658212) (lf 237595)) (node (lf 1548467) (lf 116561655005256) (lf 1548467) (lf 1548467)) (node (lf 6510321693) (lf 936833944576983060) (lf 6510321693) (lf 6510321693)) (node (lf 66528306077753) (lf 8781532959386884407304) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3825524773) (lf 954858789453594670) (lf 8707755006783841157158) (lf 3825524773)) (node (lf 12953559225) (lf 7896161313535881281566) (lf 12953559225) (lf 12953559225)) (node (lf 1876069) (lf 891803993939427366) (lf 1876069) (lf 1876069)) (node (lf 3514795) (lf 8707610877302113878028) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617319431) (lf 3391829) (lf 1071934784022446094) (lf 2617319431)) (node (lf 8781442908838841073806) (lf 963886874261880899) (lf 9003056050843736145988) (lf 8781442908838841073806)) (node (lf 1495245659191148556) (lf 9298276023513268551766) (lf 1495245659191148556) (lf 1495245659191148556)) (node (lf 7449927727) (lf 1130537660177088582) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161191059) (lf 3473791) (lf 8781397859094644441110) (lf 14161191059)) (node (lf 93696104730988573316399126) (lf 136350046027806) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103367511432038389123694614) (lf 1130531059214909452) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9298262528114529304756) (lf 6493920521460625080328) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10551816850382935736334) (lf 783715955963707422) (lf 7674728330355460833316) (lf 10551816850382935736334)) (node (lf 4362575925) (lf 138553498501216) (lf 4362575925) (lf 4362575925)) (node (lf 8523620447) (lf 828747553654112278) (lf 8523620447) (lf 8523620447)) (node (lf 1024123) (lf 1062924286098604040) (lf 1024123) (lf 1024123))) (node (node (lf 7046897713) (lf 819754092724666420) (lf 8560118009296671146032) (lf 7046897713)) (node (lf 117111478853765) (lf 9371765740242601426990) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676901) (lf 1130504673351368752) (lf 15906676901) (lf 15906676901)) (node (lf 3375389) (lf 8560117989505461846028) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355901063) (lf 3391835) (lf 7231871355800711905300) (lf 13355901063)) (node (lf 3557187603) (lf 1117010363385823299) (lf 9076843028238220197958) (lf 3557187603)) (node (lf 6510223433) (lf 747682759421771784) (lf 6510223433) (lf 6510223433)) (node (lf 15906709713) (lf 138004547862616) (lf 15906709713) (lf 15906709713))) (node (node (lf 117110136348821) (lf 13087653934) (lf 8781532967083465801750) (lf 117110136348821)) (node (lf 9076626847213796245654) (lf 105564793733166) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769431) (lf 828747553117241358) (lf 66526963769431) (lf 66526963769431)) (node (lf 140204444672215) (lf 738665111585325064) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1843393) (lf 1134993975838007326) (lf 9076734923155465437220) (lf 1843393)) (node (lf 16980091061) (lf 7822284264148849655836) (lf 16980091061) (lf 16980091061)) (node (lf 53332690018385) (lf 1107970730551590934) (lf 53332690018385) (lf 53332690018385)) (node (lf 2089087) (lf 5534689831825006821388) (lf 2089087) (lf 2089087))) (node (node (lf 26941055082509) (lf 1144021519816441908) (lf 936845485422542896) (lf 26941055082509)) (node (lf 1035937878814244998) (lf 9150539922645040398388) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040927463) (lf 1130537658700693552) (lf 16040927463) (lf 16040927463)) (node (lf 3309863) (lf 1071933684510818316) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 286739) (lf 3457327) (lf 9003056020057410568204) (lf 286739)) (node (lf 90673421238059478307651620) (lf 963870386754863158) (lf 1107982273275953200) (lf 90673421238059478307651620)) (node (lf 48933166964805) (lf 7822284278442500816950) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911047) (lf 891813891691561016) (lf 16040911047) (lf 16040911047))) (node (node (lf 13490004103) (lf 3375457) (lf 6789194534027151147028) (lf 13490004103)) (node (lf 12282388627) (lf 1144031961552699459) (lf 1062963868517204048) (lf 12282388627)) (node (lf 5839167571) (lf 1130504670667014152) (lf 5839167571) (lf 5839167571)) (node (lf 130857723297968) (lf 138005219033176) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 47832447049751) (lf 12215148598) (lf 8707754997987748134934) (lf 47832447049751)) (node (lf 3825655861) (lf 136351119769646) (lf 3825655861) (lf 3825655861)) (node (lf 66526963769417) (lf 936833944174329870) (lf 66526963769417) (lf 66526963769417)) (node (lf 140204310421719) (lf 6789149491433807593480) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 417827) (lf 783720904101576748) (lf 9003056033251550101540) (lf 417827)) (node (lf 1564735) (lf 9298113862040845713436) (lf 1564735) (lf 1564735)) (node (lf 15101321425) (lf 1130500274499485732) (lf 15101321425) (lf 15101321425)) (node (lf 1148555360443547838) (lf 8559955859918876213260) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1597587) (lf 3408193) (lf 8781388847497343172622) (lf 1597587)) (node (lf 8707709976289488486564) (lf 954868679756505152) (lf 8560226100085774745656) (lf 8707709976289488486564)) (node (lf 48933703852041) (lf 9150539929242110165056) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449976939) (lf 891820486613844036) (lf 7449976939) (lf 7449976939))) (node (node (lf 95118293049483) (lf 3162479) (lf 8560181044298291658772) (lf 95118293049483)) (node (lf 99517816152213) (lf 1144050657881211000) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726248130400632900) (lf 1130537656016338952) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727597867123) (lf 1130537662861443182) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10134659209) (lf 14362894422) (lf 7305658340891777351716) (lf 10134659209)) (node (lf 136902151184565) (lf 123157516910646) (lf 136902151184565) (lf 136902151184565)) (node (lf 1826971) (lf 738675560972320788) (lf 1826971) (lf 1826971)) (node (lf 66528440393817) (lf 7231952413996934955016) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1368103) (lf 1116999921515298860) (lf 828753596807315494) (lf 1368103)) (node (lf 12819292319) (lf 7379517371482252951582) (lf 12819292319) (lf 12819292319)) (node (lf 1876131) (lf 1130534359360454692) (lf 1876131) (lf 1876131)) (node (lf 3187075) (lf 738667310608580620) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221568645) (lf 3457353) (lf 7305793436785970806798) (lf 13221568645)) (node (lf 97318524510375) (lf 954873077803057219) (lf 9076689904751377694788) (lf 97318524510375)) (node (lf 1044945627757707400) (lf 9371954905720602493000) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906726061) (lf 1130538759554515012) (lf 15906726061) (lf 15906726061))) (node (node (lf 783713206178758790) (lf 3449251) (lf 7305649325995941199894) (lf 783713206178758790)) (node (lf 31339772796967) (lf 138548935098396) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426915254355) (lf 1130511268005314572) (lf 65426915254355) (lf 65426915254355)) (node (lf 139104933028021) (lf 9076428662987640897544) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1269899) (lf 783715955829489692) (lf 9076590807967389319204) (lf 1269899)) (node (lf 1564843) (lf 139651399532616) (lf 1564843) (lf 1564843)) (node (lf 761885) (lf 1130531059751780372) (lf 761885) (lf 761885)) (node (lf 66527500640313) (lf 8560181037701221892104) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 7046832167) (lf 1008913530592428078) (lf 1071947978161979430) (lf 7046832167)) (node (lf 581699) (lf 7379508371979579588652) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 137999850078246) (lf 7852630117) (lf 7852630117)) (node (lf 3293449) (lf 7674638245168773726220) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617434119) (lf 3408215) (lf 8707538824106122330132) (lf 2617434119)) (node (lf 3288719405) (lf 1117009266760155220) (lf 8707800060372300988486) (lf 3288719405)) (node (lf 5436399631) (lf 9372081032898448162936) (lf 5436399631) (lf 5436399631)) (node (lf 17114718439) (lf 1062963871671484496) (lf 17114718439) (lf 17114718439))) (node (node (lf 46732801187861) (lf 10940022812) (lf 8781442895090918227990) (lf 46732801187861)) (node (lf 101717107859607) (lf 100067101294636) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116066455) (lf 1130537656284774412) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528440148023) (lf 7305586267904576503816) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10671546511) (lf 864777994370547742) (lf 7674737337554715590692) (lf 10671546511)) (node (lf 4094074909) (lf 6420178592157042720796) (lf 4094074909) (lf 4094074909)) (node (lf 1040479) (lf 936833944711200790) (lf 1040479) (lf 1040479)) (node (lf 2056435) (lf 9003056017858387312648) (lf 2056435) (lf 2056435))) (node (node (lf 11745468587) (lf 954862082686738484) (lf 7674728336952530599984) (lf 11745468587)) (node (lf 1026937276495052932) (lf 9298113871936450363438) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892455) (lf 936845489918836784) (lf 1892455) (lf 1892455)) (node (lf 3522845) (lf 8560172032700990390284) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138821) (lf 3506485) (lf 6051207674188580175886) (lf 1138821)) (node (lf 97318390292621) (lf 1008913531129298998) (lf 7674728341350577111096) (lf 97318390292621)) (node (lf 57729796874311) (lf 7896107283534492270646) (lf 57729796874311) (lf 57729796874311)) (node (lf 15503777959) (lf 1130517868027969592) (lf 15503777959) (lf 15503777959))) (node (node (lf 1006739467) (lf 3514795) (lf 7231952420594004721684) (lf 1006739467)) (node (lf 29140480991253) (lf 1117015865977405536) (lf 9076861048134287851600) (lf 29140480991253)) (node (lf 16309199059) (lf 1130512367248523272) (lf 16309199059) (lf 16309199059)) (node (lf 129757943038128) (lf 1130534363923857512) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 12282159251) (lf 12886237248) (lf 1044917583902081046) (lf 12282159251)) (node (lf 8120639543) (lf 105565196386356) (lf 8120639543) (lf 8120639543)) (node (lf 12691900407449987498056) (lf 137998239465486) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 140204310323383) (lf 747672310840082440) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1466531) (lf 878300894926897196) (lf 6789194543922755797030) (lf 1466531)) (node (lf 8523358271) (lf 7895981169550786134046) (lf 8523358271) (lf 8523358271)) (node (lf 876645) (lf 882795697320525860) (lf 876645) (lf 876645)) (node (lf 8523849825) (lf 6124994649384040972300) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 6789149494732342476814) (lf 1409359877)) (node (lf 8707709976289488437388) (lf 1008911880586788928) (lf 1071957873766629432) (lf 8707709976289488437388)) (node (lf 114912455614661) (lf 9298167925027583557696) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040943819) (lf 107762542116932) (lf 16040943819) (lf 16040943819))) (node (node (lf 94567463469188) (lf 3342703) (lf 9002947938064399990804) (lf 94567463469188)) (node (lf 134702591025317) (lf 1144052856904466556) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470319301) (lf 1130481581190922252) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727329169461) (lf 5239505895649074839560) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12416376969) (lf 15033983072) (lf 8707610890496253411364) (lf 12416376969)) (node (lf 516147) (lf 109964048269376) (lf 516147) (lf 516147)) (node (lf 2056395) (lf 1130500273425743892) (lf 2056395) (lf 2056395)) (node (lf 66528440295513) (lf 8560117987306438590472) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 127005875364007) (lf 1144021519279570988) (lf 7305793449980110340134) (lf 127005875364007)) (node (lf 17114325151) (lf 9371765731446508404766) (lf 17114325151) (lf 17114325151)) (node (lf 1892515) (lf 792724804284579878) (lf 1892515) (lf 1892515)) (node (lf 3285391) (lf 9002749775282748817420) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074183301) (lf 3457357) (lf 7674737325460087685134) (lf 11074183301)) (node (lf 131403519221903) (lf 1117002666804314179) (lf 9002947964452679057476) (lf 131403519221903)) (node (lf 128656485138570) (lf 9298122900026426048596) (lf 128656485138570) (lf 128656485138570)) (node (lf 16980484269) (lf 138001997561926) (lf 16980484269) (lf 16980484269))) (node (node (lf 95668115988614) (lf 3391869) (lf 9076536757075279380502) (lf 95668115988614)) (node (lf 65424767508503) (lf 98966650126366) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426915254295) (lf 1130517865075179532) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664461525) (lf 6493893499862860808200) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 85837127663780156267462668) (lf 954852741669879836) (lf 828752497295687716) (lf 85837127663780156267462668)) (node (lf 1466523) (lf 138552693194836) (lf 1466523) (lf 1466523)) (node (lf 15101304989) (lf 1130537656821645332) (lf 15101304989) (lf 15101304989)) (node (lf 136905641238713) (lf 9076689871766028861448) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3825606693) (lf 1135002774548742190) (lf 9076843010646034153510) (lf 3825606693)) (node (lf 1663171) (lf 8265042159511796252716) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 1130533259983028262) (lf 6778560549) (lf 6778560549)) (node (lf 3195157) (lf 8781442889593360089100) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10134560903) (lf 3178841) (lf 7231862348601457147924) (lf 10134560903)) (node (lf 106114751783085) (lf 1135023662652096579) (lf 1044943972181147718) (lf 106114751783085)) (node (lf 1504253957957533710) (lf 1130481580922486792) (lf 1504253957957533710) (lf 1504253957957533710)) (node (lf 1144045712696983726) (lf 1098992668690514000) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 12147925139) (lf 10603749406) (lf 828744800714293270) (lf 12147925139)) (node (lf 135801968418983) (lf 117659287601196) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108003719927611542) (lf 738668406630473742) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 113038991888536552793096246) (lf 8781325793804024987656) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 15100797085) (lf 963857187447529502) (lf 8781541981979301953572) (lf 15100797085)) (node (lf 8389107741) (lf 7379481341585722294300) (lf 8389107741) (lf 8389107741)) (node (lf 17114603743) (lf 1044920335768289302) (lf 17114603743) (lf 17114603743)) (node (lf 114852565098911132447113276) (lf 9076870015751124008968) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 15772016811) (lf 1116991674574110772) (lf 8781532981377116962864) (lf 15772016811)) (node (lf 5839052807) (lf 8264961099116549947444) (lf 5839052807) (lf 5839052807)) (node (lf 7047274535) (lf 1044931880975925296) (lf 7047274535) (lf 7047274535)) (node (lf 3473695) (lf 891789697939456012) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138823) (lf 3506487) (lf 6125057700878335901710) (lf 1138823)) (node (lf 97318390243469) (lf 1135007172595253302) (lf 8781532985775163473976) (lf 97318390243469)) (node (lf 57729259986953) (lf 9150593966940080570422) (lf 57729259986953) (lf 57729259986953)) (node (lf 16712016103) (lf 1130531062167699512) (lf 16712016103) (lf 16712016103))) (node (node (lf 13624254603) (lf 3309923) (lf 8707691946493453205524) (lf 13624254603)) (node (lf 64325255864341) (lf 1144037461594194016) (lf 1071986461069115480) (lf 64325255864341)) (node (lf 8929188018558074372242) (lf 137997836812296) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577896691) (lf 1130538761970434152) (lf 16577896691) (lf 16577896691))) (node (node (lf 14429642887) (lf 13423108168) (lf 1107967979624792086) (lf 14429642887)) (node (lf 8120705081) (lf 123157382692916) (lf 8120705081) (lf 8120705081)) (node (lf 1827037) (lf 1130533258372415502) (lf 1827037) (lf 1827037)) (node (lf 9372063017957968363702) (lf 6789194527430081380360) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 88255274414894044026257412) (lf 900827139401121836) (lf 792724799788285990) (lf 88255274414894044026257412)) (node (lf 4228243487) (lf 7822203200455068467230) (lf 4228243487) (lf 4228243487)) (node (lf 843811) (lf 936838892849070116) (lf 843811) (lf 843811)) (node (lf 8523620417) (lf 675616915825278988) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 2483134469) (lf 3260741) (lf 8560036925811680657422) (lf 2483134469)) (node (lf 61026184060967) (lf 1116998268757762112) (lf 9076843020541638803512) (lf 61026184060967)) (node (lf 114912455614601) (lf 9372081002112122585152) (lf 114912455614601) (lf 114912455614601)) (node (lf 1941613) (lf 1130531062973005892) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 3277173) (lf 1098959680724205588) (lf 1171471)) (node (lf 134702322458773) (lf 98966515908636) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470204565) (lf 738675560435449868) (lf 134704470204565) (lf 134704470204565)) (node (lf 112434676557187076642734132) (lf 6493884492663606050824) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1515657) (lf 16644595832) (lf 7231916400593078714404) (lf 1515657)) (node (lf 1007667) (lf 136352327729216) (lf 1007667) (lf 1007667)) (node (lf 6510321749) (lf 1130511268542185492) (lf 6510321749) (lf 6510321749)) (node (lf 8121131097) (lf 882780299661443080) (lf 8121131097) (lf 8121131097))) (node (node (lf 1035927981061849222) (lf 819750794189783086) (lf 8781532975879558823974) (lf 1035927981061849222)) (node (lf 11806208975238779568176) (lf 9150449838557864919070) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990851) (lf 882796796832153638) (lf 1990851) (lf 1990851)) (node (lf 3350935) (lf 7674593209172499939340) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3457359) (lf 9076734911060837531662) (lf 1105927)) (node (lf 131403384938639) (lf 1144024269602144328) (lf 1098986069003272260) (lf 131403384938639)) (node (lf 7315628101) (lf 9372062998708729348180) (lf 7315628101) (lf 7315628101)) (node (lf 69826438324271) (lf 1062958374113345606) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 3422740499) (lf 3359103) (lf 7674593214670058078230) (lf 3422740499)) (node (lf 93696104730989123407855638) (lf 116558836432926) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151174) (lf 1044912086343442444) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9298276040563618513076) (lf 8559928836122088685576) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 8117414155484147122316) (lf 1144021518205829148) (lf 9002839860469435924516) (lf 8117414155484147122316)) (node (lf 2056347) (lf 138552827412566) (lf 2056347) (lf 2056347)) (node (lf 1826911) (lf 1130494776001740822) (lf 1826911) (lf 1826911)) (node (lf 1121531563521933496) (lf 9002947931467330224136) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 7046897701) (lf 1144009971319988270) (lf 7305739412282139934768) (lf 7046897701)) (node (lf 4899512325) (lf 7896026214343152943150) (lf 4899512325) (lf 4899512325)) (node (lf 15638241445) (lf 1130537658029604902) (lf 15638241445) (lf 15638241445)) (node (lf 3277079) (lf 7305739392490930634764) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11208351879) (lf 3293529) (lf 8560027921910960783380) (lf 11208351879)) (node (lf 105564995961004) (lf 1008923970718318659) (lf 1107994367903858758) (lf 105564995961004)) (node (lf 1712209) (lf 1130485978969063432) (lf 1712209) (lf 1712209)) (node (lf 16040927441) (lf 127553751547992) (lf 16040927441) (lf 16040927441))) (node (node (lf 14295474325) (lf 13087637548) (lf 882787996242837526) (lf 14295474325)) (node (lf 7010591510958326464662) (lf 139649520484396) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106603593) (lf 1130494775464869902) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905775538391) (lf 7231862342004387381256) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1581213) (lf 1008913529518686238) (lf 8707800041680603316260) (lf 1581213)) (node (lf 16980123837) (lf 9371729701549977747484) (lf 16980123837) (lf 16980123837)) (node (lf 17114587295) (lf 1130534358420930582) (lf 17114587295) (lf 17114587295)) (node (lf 1139548161054572732) (lf 7231763265011608305676) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 26941055131685) (lf 1135006070465912884) (lf 8560181059691454447664) (lf 26941055131685)) (node (lf 127008023044231) (lf 8265042163909842763828) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986798663) (lf 1071953478740197424) (lf 7986798663) (lf 7986798663)) (node (lf 3326245) (lf 936825694213242892) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204363) (lf 3506491) (lf 7305649321597894688782) (lf 1204363)) (node (lf 103915460010125) (lf 1144021519950659638) (lf 8560181064089500958776) (lf 103915460010125)) (node (lf 57730333745221) (lf 7822320312737077985344) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241481) (lf 1130534360702631992) (lf 15638241481) (lf 15638241481))) (node (node (lf 24740957888523) (lf 3260777) (lf 8560172037099036901396) (lf 24740957888523)) (node (lf 93091568025198314593337380) (lf 1135043453861691459) (lf 9076861061328427384936) (lf 93091568025198314593337380)) (node (lf 64327403610181) (lf 1130533257969762312) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880243) (lf 1130537662727225452) (lf 16577880243) (lf 16577880243))) (node (node (lf 100615985488007) (lf 14228676692) (lf 9076897045045469675542) (lf 100615985488007)) (node (lf 12953526455) (lf 105565330604086) (lf 12953526455) (lf 12953526455)) (node (lf 1810587) (lf 1130537656418992142) (lf 1810587) (lf 1810587)) (node (lf 9372058511608756486326) (lf 792708307113869320) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1026919682631049378) (lf 1008900885470511148) (lf 9076590809066900946982) (lf 1026919682631049378)) (node (lf 12953575599) (lf 7822230222052832739358) (lf 12953575599) (lf 12953575599)) (node (lf 1892581) (lf 1130531060825522212) (lf 1892581) (lf 1892581)) (node (lf 8120967233) (lf 6789140486433576091660) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 4630814725) (lf 3211591) (lf 8707655914397899292686) (lf 4630814725)) (node (lf 61026049777679) (lf 1135014321366990912) (lf 8560181070686570725444) (lf 61026049777679)) (node (lf 128106595131529) (lf 9371900862525073948744) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315693613) (lf 1130534361507938372) (lf 7315693613) (lf 7315693613))) (node (node (lf 2080497671) (lf 3252619) (lf 6125057705276382412822) (lf 2080497671)) (node (lf 9002839869819446395028) (lf 116558702215196) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098995421161226388) (lf 1130500272888872972) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139104664576213) (lf 8559919828922833928200) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 253979) (lf 17046986878) (lf 8560081973902582349860) (lf 253979)) (node (lf 1548459) (lf 117661166649416) (lf 1548459) (lf 1548459)) (node (lf 761941) (lf 1130517865612050452) (lf 761941) (lf 761941)) (node (lf 66528305946681) (lf 9002893888271801679880) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 2617548809) (lf 954858784151855150) (lf 936839987864404006) (lf 2617548809)) (node (lf 12953559217) (lf 9298113863140357341214) (lf 12953559217) (lf 12953559217)) (node (lf 7315726437) (lf 1130512369261789222) (lf 7315726437) (lf 7315726437)) (node (lf 3547567) (lf 8781397853597086302220) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 3424597) (lf 8781713106670514438158) (lf 4764803079)) (node (lf 8781505959783715651726) (lf 963886881576763476) (lf 9003074065242245660740) (lf 8781505959783715651726)) (node (lf 1495254455284170764) (lf 9372062999808240975958) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 8523735087) (lf 1130538759688732742) (lf 8523735087) (lf 8523735087))) (node (node (lf 7748434236364146507923) (lf 3506559) (lf 6789194535126662774806) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 138549069316126) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116164807) (lf 1062934733606715404) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298276040562678857908) (lf 7231790284410349322248) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10551960965571011592206) (lf 783713201077731358) (lf 882795692824231972) (lf 10551960965571011592206)) (node (lf 4362575917) (lf 139653010145376) (lf 4362575917) (lf 4362575917)) (node (lf 6510338079) (lf 1130504671606538262) (lf 6510338079) (lf 6510338079)) (node (lf 1040507) (lf 1071931485487562760) (lf 1040507) (lf 1040507))) (node (node (lf 7046832137) (lf 864790095440904244) (lf 8707691961886615994416) (lf 7046832137)) (node (lf 1026937276696404162) (lf 9298023799943902789678) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16443547845) (lf 882802294390292528) (lf 16443547845) (lf 16443547845)) (node (lf 3391773) (lf 8707691942095406694412) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13356032135) (lf 3440987) (lf 7674593213570546450452) (lf 13356032135)) (node (lf 7717953587) (lf 1117010368419266646) (lf 9003074066341757288518) (lf 7717953587)) (node (lf 6510223433) (lf 1130494775062216712) (lf 6510223433) (lf 6510223433)) (node (lf 15906709681) (lf 130852286480472) (lf 15906709681) (lf 15906709681))) (node (node (lf 7822230220957683957892) (lf 12080930868) (lf 9076680872263355498518) (lf 7822230220957683957892)) (node (lf 9076653869361651826838) (lf 109962840309806) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426882121) (lf 1130504671069667342) (lf 66526426882121) (lf 66526426882121)) (node (lf 140204444672183) (lf 8560027915313891016712) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 123158188507292) (lf 1135014319085289502) (lf 1044925280483475492) (lf 123158188507292)) (node (lf 12684992669) (lf 9298023790048298139676) (lf 12684992669) (lf 12684992669)) (node (lf 6510338137) (lf 1130538756467507222) (lf 6510338137) (lf 6510338137)) (node (lf 8523800687) (lf 6051198665889813790732) (lf 8523800687) (lf 8523800687))) (node (node (lf 59926672416805) (lf 864791194952532022) (lf 1044931877553242160) (lf 59926672416805)) (node (lf 8486466154191170060422) (lf 9150548929844295155764) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577798375) (lf 1107982275759226928) (lf 16577798375) (lf 16577798375)) (node (lf 3375405) (lf 1098955282677694476) (lf 3375405) (lf 3375405)))))))
set_option maxRecDepth 524288 in
private def p38242 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d343a793cf22fa45ec89485f72756132c349876d107e210c4658885116a230c35886ef09460b449e19072a71707240ed91292276062c9dc44f1a2ce45dc9e4914d279e44a427885ab0b3e17f42ff91790c4e45f42fd818300be0f1c8b993ab107e20f446588c9112a1f042ce80850d2600cc017917b22ba41cc25b82b10db513c68bb9173279e44a40e2913b0bf6017c278917d2756132c4218885115a230c33c91790e56189c3bf86ed03521982278d3cf225217ec9e8818300be0f1c9d78085005e4e2c83993c507e220fc46588950d221c5c6cc867922f202d423584f0a75f0f1c3e187c91196208c44a88450d224ebc1f853d1858a017c9e690c905d645f49d5883d11921f04094c085005e04a483953cd80be0f1c26693cd07e14eb604980ca8d231a442ce867927594f3e02f83c70316180c98f81b721920b14174917d270e13549e6c83d1082232445587c10fae4f2e042800302194f268b381c903b644a489d818b0c064ee69dc81b4a78f0ba40db53c5899a4f0e09490c88e3b0f1401983d9273a128438e917b056241ca9e0c13320e54efe3ef87eaa77b07bc1ac5349a2ba10c41fe46f1a69220ca376c6f10b2a1bb29ddc03327391c7601983d9273a12648bd85d30e394ee69d493b7849645e42359020a76b180c98f53b38a2a21f49d8c8d1111216129d7c4c50e354eb63139178a7570f1c2fb84cb07e14ea61269314a74f014409c53a59086221445087410c29086e099914c841f086c1078358a747210c30a888511414e869a2889aa73f11ac8bc539d878a172c24f83d889e34d5c81044ef89de1484278539b80fe4be29ccc48d09d94e5e34b85df0b754e560989072a72712841ec5391a70e4e3e9c4810c905b0f2c416538d809205449b0538b806200b47d25389a6fe21029c3c5f709aa0fc23e3c8850f8d0bfe305807307fd0bf617e834505fd4e162e9874f0c454e0e030808f00154e0634b874b0e350fe61e683f8a6ff22ac3eb42c380f20ff215fc2c3067a0afa971c07f25c54df608a857509d94dee07b855309791bae2ce86eb112a232c45e53798a3a145c1d48786a6ef1bfc98e46df8312012c0ce46d98dbe168c36c478986860cec3c448039162200a9bac1e504894dce2588532a6e31a5c36b42e58d2e177c36b42e185ca0b841ac536f874a0bda9b6c74320b14dae04980ae8e3b1a5c36d47198e3216ac38e41b98c1a06e29b4c3cb0a960f9a9b3c8e110430ce44178820902b231c40a5365844e08bc0f480aca6c71c5c38a82f509d54d8604980aca6bf051c0a080aca6bb123c351535b907e4d6646588b4a6af024c0645355831a07a40145353803616ea9a8c3c700d60fc245bc8ab116d4d3e1408358a69b062c30485baa6974d2c58d86a916254d2e35586ad169d4d2646587c2a68f20f446487c0a6270064989485f918e217a34ec5bb0ece1a742995345919220f29a1c7670d3214ca369c6d30eed4d0629c845c816b15dc1d78788816302c400780b4a67f1d942b987110f0d4cf609f83970182058a99dc6cf0d7e16ea3bcc765074615bc3c3860506ee15343bc8629265d4ce62b793378eca4cd61d18788a667136c998c7b90fd94cbe3b187770ef21a5c2ec85baa65b062402285e1055e068a995c05107c11eae00587ab0f514ca6317844ea64b01f499253278eca1bd43c385210d454c961e684e70c161002991c5d507bd4c8698387c4a63f062c17381b6a63b0ea43c244b38efe1982257c4af096614ca98dc57b02fd4c6630181b6a62f18343ac53158316180c0da5313803e032243ac3cd086a18041ff47af8f5e21d4286478b8eca1e2a988c3cb0312014c01452d988621fda68dc5db07cd22e6002800125b11f3e46587ce914f232445347b38f6622e268ccd1b1a3214ca987c5e300a60f8a96cc0eb25b214323fac8cb0fe94c36262850ca617059c0665309886a1fde30093048f6f1edc3fb409b828e026a124c249048e0d62983c8ab10e9026604c80c887f70f341fd5305879a0ff297cc3cd25f14c0e13992f5873e0f0a3f4d2f50fd14c0623792b18f761fba42bd2b110ad4bfe2b992fd8eca1e2297dc76503721824306878aa5f3183c1fe52f78c1a06da97ac8d9110d4bce0f3825ea5e30f3420052ef879a183c20052ed8316183c0dc485391b2214a45fc8370fa322ac3e848a3917e228a975c6970da94b6696c87ce91cb22fc47252e98a9a0df4973c7630ef14b964658832a5c7183c0db52e1910e219646c886490d31f7c44447bb8f76215a400c8d110011ee63dc886890d721ac4478816a5bf0dcc96352dd8a1a4b6e41992d9919621c296bc80d118e1f823c2c7650f094b5641988cb11394b4e0a1814701914b460f3825aa59f167c38b52cd8f7a234a965c301069a098a964c18d031e0d62963c1e704554b1619f825aa58701b4045800f0191224e1c48892a583209c3efc8d10fbd4afe413880b91a2202a95ec3cf07a214ca95dc919122e00a295cc4f9090e12aa95bc07d07f94ad614081e706f20d62959c13d0a92052a449c27b05ad20b62ef83e48ff323243fc40cd819a005c06747bf8f7e20b23d3c7a711261672958c8b111b9201e4588806900b236440240db81b600a2957c48d0979233e46888cea55b2094955c8d90fd11fc644787f091af236446b47bd8f7a1f92954c0a515e54a9e31a83530a65) (ReplayFast.packedGroup 6 0x1c843a6874f22e645f48bd82d10bf2133c34986ef1182231445588230f8a1f6c9e54661a7a601e481080731df601f4864807f2252180402b9173038a44ec6cb915d1b320fd4330917d05a2133c33c91790e561dfc60a931d18bd19861e2867f22ee172438e88391066232c44287fb1152225c3304d999b32188c9c285d122f645dc39b876d093e312461d85510ee54f4e039807f108b44a49e98efa82d3034c8ba8845026e05a29e2c0d52783128401e80ea82d345d40b480d2a707128c286483d8d2e1c520b4c845025a4e0c894884500ae432477d91670bf60f1c8b984cd07e220f446487c102d202129c1c84500ae01ec03b916721923bec8109173099a4f043d4c02f01aa1ea40424845a2ce4f1403891290bf6453403790c905960f1c02b93828fa70a5c25280ea8f531f0446487d30f92208c42287c311961ea41e383f10216165c05d800aa7a707248a6539189aa0b3c9c853c59df645340e4912900ee40848b38efb0986076c89d44c38cf24e7a069d17501a63bec9ee80d31df645d409b812b229a459c9e290c9098645cc2668069087e45749f0939489870b1416584c2a78b4f148a680690116004c023804322ba41cc9ef872127a645cc89484cd0c0606dc16293d6a7bf022c0219073008e45740098069078e45cc26693df22520b2c9f0c74527ad4f7e30181b70c460b142de93a8a7bb0f34300843907f94f6e0c592e2a6331c1417e44c3a252062c98c44bf897e146426153d98f661ad29ebc0d50942043428693d58fb6208c43c53d3a29a0b2c2fd8069078e4e0e8b984cd07e2210445587d7021a03549ca47cb8e0a13ba061c5fb00d6060c1e3808f046a4e0c3da87b10f52208c44288cb108a1ff43e583f1035a041c06143e587960f929e8c5290a4613a29e7d36f074a0d3412c53cd8b7607bc332825ea793010404553c5825643229e1c43f02a94ea601e84a101aa0f640868831271723243e94fa58c023e9299ac3cb009a0f8a7d2c3cd0c420ff2376c77f0dd9230e41984a1119621c428846918e56317a330c1830cf245e42fa823f0c4e1a440d68661058a1df438b48af81aa0432358c1670191164e12593148b1f16b42d780288803137c2994169805e4f02094c1690191034e8ba80d3025210042c786b122ed163e20081290b8e45ec3a7914d039244a43018fa52716459a200c1290e924ea48bd85c722ed04a62c79129038a44ec0948d9722ba19fc2e49176825310042c79129039245348b3917d00ba16442c691732756132c421883d110a232446187c10b2645f402e82d1025243222c9d1730e561bba200c58f2252071489d81c9229a01742de85930b1a36642ff84010c4645dc33c85c70b9245ec8ae8697086245cc8b393d127021c5c2628573266a0fc4196883d0562232483987c1005e02122c7c5bd0b1a163c0c58603036a06dc3118231058a4f248be93c3229a4c7c864805b278a45742e4803322ee19c44579178a78b10c48b993c522cd4f0e30193c322e54f26301818b036e10041749177229a17249e48d9722b94ebe37a85baa693017c9d546f38d360d62278c2ef05e60d62069d17501a613c49d486b18d624534379874f22f645cc8be818b0c0606dc98f82c521924f148b383cd2692016c9d753c58bee4f329d4c74d229a1ac60ed86b089e3034c200917d09e218046cb915d0ce219fc0199179227645cc3bf872b03b607148a69129263e062c0db90c9058a016c26780850dda1f24456c823118913c6069916709e2180c379d129038a1ac633f913a8b33232c44a859c89e310048be85f700be0f1c338867f22f244ec3bf81db038a4534894931f031606dc0da90c9058a08c49c384d51086221445688c30cc2166437944018bfe19fc89d81db038a453489482e9056b062c0db40d3a2ee13c41e68601056a1c84200917d01a644a40e4914d0e9e45cc8bd86930eda4d24019849f273a1ac43d9c7b3107122ee46488ba81a713c415a840122fa18041e69177031606dc0da82c5074a45cc7d2914d263e0b7c86484cf01a64d227d2c601031606d4118917d03b644ec9d4824b22f2408402c8fa525b245727d2c5f10c4e00cc457c0850f92208c45784b2880318041e6874d229a0724894818b036e1c1420042b589e245cc6cb915d056a3e9489481c522764f140e2913b22fa17e402e803322ee19e48bc872b0efe189c04287c9104622bc33081a916514f168be91730cf24c748bc872b27713e9627882b522fa365c8ae91730c020f348bb818b036e06d49e182c5074a453498f82df2192133c06942b59b2e45740199173056a44a402e81c9229a1bc438e42b58c02062c0db82b50369365e300843102ab175431140d380b636646cb83c5006602143e187c11196232441987d3273a0f64086917b08b2126425080d31f4a41cc02482b1005203fc04a815506b14f0e8be818b036e076c399913b275245e48be931d27731dfc5b142b5a2e636646cb82e905ea0bbc8a690c903b6016c89d8249056a17542e9915d22f64ebe01988b5a73a1bc63788084856b45340ed913b2192016c8b986010106188c139843122ba1d140198b37010a04e418887c31632232c15a8833273a45ea278d17722ce0f1c2788721116a179c30185fd0bfe44a48bc917d03060724313914d0e9e45cc8bd84cb0efe1a4c37548b58e42017c8b9938b229a)) (q (ReplayFast.packedGroup 6 0x2a965c3a525954cfe00483fb11814cf6893914b038644e2995c7a510614bee97d914aa653109420c916087ff181c1ff5323a0461094812531f8eb61a5c3ac530f8bb60f8a97dd13903ba45aa814c3e50bbe40a297cc46708ca409a460c8c122d2103c8bf52c18a4212f2953d2a7227e070c89652a78396077489048d9849a234630481b4919323248b4840522bd232620c840d22b5231e3e8800a91831094206916a9167183c1ff48b18c020ffa455c60d26c5033e03a80ce913301b4982489783164bea449c769254d223e1e59396911b0f1c9c346d38ec61b4a3bcc7792671221623d9340829704f40a5415d827e05720b1c13f02c51dbe3ae876e832f06040cb414d827a05320a7c13d029d220e182889282cb04fc0b24161827e05820afc13f02bd06b60c181ac87e30f1c1f847818ebe1e02417c41f25811fce41787f28fcf20bc3f34823911e22323dac8230f691f2641187c88f6322143d84877910a21da421c88510851f6644287d8909f22c442748479162211a406c8c710192076468881c8f5b23443d6484b91a2212a34ac8d90d29207e46c881e902323644084881915623023d2c8c90f491a5645986948b3b22642ce487f912e167228ac8830a2921f643f851490f7220428a481f90f6145240ec87d0a290ce640f83389037207419c47ad90360ce2005c7ad00151e963d2800a8f631ec400547b58f6a002a976c60707f10bfe1e682fea5c710549a442c3879a0b0a8bcc76726b91e262b78788a2eb0f3c99451738ad24cf28b3c3cb2655346e1e58d1aa2bb0f2c991514d80f64c7a06fc14501bd1a8e3b386a283e706340f947838eca1e0a3c3c7650f0d06d60c581b48367062c0d9444f879e113a0abc14102ad06960c481a4834706240d1419f8312067a0d0c189034106c60c581b087c30f2c1f043e787960f9a31ac7690c691dde3b187768eeb1d8c3ba47738ec61dca1ffc3cd07fd0a2e0c7828a892f0f4424b419d831206720b5c14302d51dee3b1877a87c70f2c1f143df87960f7a462c07b1189139e30584e6a27701ec9da459380ee164a894c3a9267d02d63b280b4a19301fc976502187964c3a45ec06500d6405a454c34d068e0be23edc0290b5a06d210dc48d09d1002610d812b0011033e0c580cf022606c20dbc6970e3d002600487db229a086c45e90c9036e0184810806922ce183c89d883380e2062c12581b4845f0b149ed41b78fb6086c45e8071036e20cc30788a8845308a419f822e917b1f6c45e48cb883e45d245ed1290012072c8a648338012453445e821b036e01cc307930525c606dc10d914d0866457400485c3031606dc307821b00e606d412691790bd245cc3a38615113a232c41992c127294bde0399304a5c700248a6913b83ba44ea960c03d22e94ad6039917d8c0e4c12839c07325f13bee2ed9334915b0e9495a47e58fca0ce4447881e912b01c40b441b7843604c40db87db826e086a3ebc2d10fb506de004914d117a459c004914d22e6104c83985ed078e086c0c58071115a432406a84cd112a0fc48be88410c1a22ac3eb88af058a06da456c12b04351f6e08686ef115a1f6a462c18b05ea4bda44ac3c7272120663d5883e8437002477d81e1229a086c02f881922cd1ea622593048ddb4f54086421b84363bec00481e1229a073489487a900fe05a48be91730e5e139486484cf112a44ec0c5860f036a09348bc92e3058a22bc3ed8823118a1bb23d4c0091df607848a6812d0f514ade0c582e90c1a06ca3d4d0c90f52086e83980091df6078410d517b831606dc0da82df04911ea60048efb22ce0734894818b03c2453444a913b22f601dc81087a922fa0ba430681b3049a4e7a3d4c0091df6073489480772042105c26a87a8a2f73bec06a800922ce105c1e381cd2252062c0f0914d112a44ec0b4917d270e135442088ab0fae043416281b7036218249db4169831605a28bbc88910bb234442e5175878a170c9c94d99a5820eda422c3c71089037606e8532896b12d49b94c5f894a0f661e283d8982b0df41ac41b980f6062c17a81b8917b072c89448958012077c77d44e583161392422c4cd07e1206602e8819031644a241cc18b05d24b8a40cc05d00b644a486484e585ce4b8a261c07925e10ff625493b110b905a630693c681a701fc97740098986034c20191750c020f3442283fd227620e48ba84e50e9a45f440c82d10bf2019c3a7917b0d261c848b984cf0dde231441187db021a002433c867f22f245dc2e3816887fb20648ba84c30c020f340698403038a0ff2272d175098618041e680d3080613941fec3fd1df513968ba84c3112a034a200c4e5080122566cb889491530f344544845a56e4322273c3cd00fa139c1ff4819a2ea130c30083cd01a6100c40c91289073130c8ba860101a6100c1e6883907fb01cc1fe483990722112454c40307f922568ae842122e520e68ba84c30c020f340698403103301fc1fe41698be205a2261c8951df604dc44a8efb229a130c89d883900e22062261d1671072225477d806d2042130c8ba4895a2ce034c20a91729073459c0699173080e457420184150e3a3bea40cc1c322511fee2e584a50d691c76023808a8cc3236440c833882d3189c37788bd118a232c41188950fb61674003810c81a745d4069805702d201fc03e80732252432477d93d30cc2) (q (ReplayFast.packedGroup 6 0x407c83092fb88d24a3a8b7c2170341018e095900b253e447403192810e3b01cc9ee4063826242f494d871d203e418403185fb108a1334420937f115e0b2c6ca50cf908a13343d7c7af1081206606a808f006a0f1c40c8844a05701140ce471d88064a6c815929f0826107c940926100e61c72815d02b21971a0c94750c7807a0f1406a88c7278940ae201929b084a103494f928100e61fda813c073204710e4045501fa0e201b4813926120464a7c023808b08664a0494d901f080604ac88e8069099a2114420937f115e0b1409b92390396474412581b0a04f36540368ea31d42409c8c5804520564a7c0e591d11066092c2cf81b10342068c1408215041a0d641d380cca057011481584410bae4a3c0d082172187114c8045071826242f2815c06d011601148c581372472409e0eb81bd253e164c8e85023808e10fc045501f8bce17bc41991d0a01f1d1c6ca500b8396365609b92389777204c16b48d196aa2d6c27a8b4c8593095c4684153a19613348674109821201c40a982c925de407a164c15302120b2420190231776409c2f9812b201e01a4266884510824dfc0388131026e402c80d88af058a0b3c15a860d20552eee81183c700e2100c30482b5058a04c4095900b201e01a426688af26fe2104422858d0bda4ea4812843f20392116034884491931a4c9ce86ef110220da0a9c00908ce054a129c4cd2185054e095813702620b2408492fb00e2180c15a81b5087e10e4308840300122eec8ad90712296431c030916f04a6114c3a28fa31b2a364416293d7119213c40a984510162088c8b64213842618b496a53e7873a0f0a9f2c81d11114f3e14082b8a5f74f3c97d53e38c1a06d29efc7290c29227e30a86ef1102227a97dc13725f54e461449178a5f74f7c9c892faa7c307bc2dd53df821201c400488d922df4bbc8b753d5913a18529e5c4b707cd4e46084807125dd4b5604a81f299e723248634bbba2d210e48bf48bd905e15f696a8614821304242be8137272115f6164857d087204240048cf30012119c16484390e8a04dc8a5457d821204dc5dd81370e821d148a841098592100c2be8439087e042480b9023203e407445e85fb0256403c26683f110824c1c9e553d3894214329e5c1310a1a12848054109859215f421c8009279604249e7c46700110426164857d087210fc8ad91690806002409590c7026e04c48a59071059604226c6c3a906b115f62be8d8d202d41b69838840a0d34eac26590688afb15f4004906d2797119c893506d826e41b29e3c54d0ee54ec62df93a2a727170430a506d8afa0024836846722d54a9e2df8614a0db15f400481cb254d41a642093070a1d15f62be912d059210cc892912b0012100c836813120d141b62c188c28afb15f46c6d025039604dc80d4d898c0e4bc22bec137059210cc9d88bbb0012100c095857d0262454486682cb20ee042606a803d09424e4c1e28063030621c443792e50f564e2c3fc83d90212163405c81ac8afb0024164840308662eec9d8812b00c6060c0e58131218636246c683c520da035401e882f094220c441b87a50fa24c1c04793c501d2144428683670a7a05342be84c9276b207c3ee48c3918620ba9d8d161039645229cfc4a30a214e4680d874520454e263a29134a67f152c25d40f181e2037a99ec5cb07b14ca689e84cf228d460e19d8300a2e3171c3b686b6a05317fc3a6862285934e5481482c9008204ac8b8900f2046407c2668069026204dc80593972036405c16585fb115e4e241f85171a2e200240959029272a0b2409b8041272e119c8c15323807a4e728c1c009230619e48b75183a296431c89382cb227208d459093cf15fd45c68b8807127920b22867c4d52305432e86584cb219d45c609b939522e24be680d90250396405a8b8c00922e24a9e233914aa2e3119c8b581cb224d40a60049029272201cc4589322a0530b240209395272e40a285fc5210b1540a60048137205120f62ff8749107940a6460916f0cf24cf2677c28701bd160695391512246071c89a42c9859200242c08f7108a640722c0c2c90b024e1c67780088b030024164858119dd33ce233916899df119c8ad84531f45303e03888d89193133426791708b0300241648581025601cc17f88b3026204dc17e88c9177601846079189225a0b449da4c0f981e4524836915922460f142e182d119dd303e607912520d244cc1e285c3059e33be26793a8981f0b2c59048c9a19a430c0e590be8b03232403988b12652457c20d917e859304ac9cf933f0012408c1649025270e407c09b901b25f219e480c93b10386405a164d00f19de33cc0238c0f203e01a426685ed07e221049bf9307205215f42c08131026e402c80d80d5115e1d1c08582c90a1a058c24e87f30a2940a628785090e7612648144c0fa01e01cc17f88b32056405c16884cf0e5e303c621832305f94e7e9cf93b78baa011c1f153b5899e303a9d8c0710e394e7e09b9395008e0024233916b2296072c893939780e2022a5ddd14f22fe072c895482d896e20b25d3cba7061e2eea9cac07307f54e4e2c18510a723407c2069022a70f01cc458533f808e4cfc9aec5d507c54cf69ae933d081a44f40e1912aa6e715dc0b553638ade162a8b7c46708d245ba9aed14b081a453a99fc009267e01cc46053499b2236542995341a6fe) (ReplayFast.packedGroup 6 0x3a8494793f122f6012c861926085c701fc233928085bf018c0ef8f6c841b085430480631eda3a8c750824d036a06cc00b800d0cf24a7c0f081d92472462c17182df27f60d64106863103e54eb62d885a10db54e7e15781a2a727014c1f252a584964eb2951c2170d111ac603a86b0a537175421d9334a2f7014c9f8482d80a220b288ec461109e21ea865c10d217b131497850098bae317e15681a290eb01f43fb47c38c0245ea124c0fb0579087e14082fa82cf059c03a9356842b4a8c0318f6d043e00ac10a929f10ea0924804804d00960124930918b217a06fc0e885cf23a2482c2c9906100b202143e192e501864a6a43ac8752196482a43ac0631eda07448c5805324c2108494d4249842a4a7c015800d00c63db4124920b038a076c0e891d12472462c301913b00a6013c15a911d24c242f4162805b01aa02143e0938b021a131462f928f10ea4fa49404c5f88ca317c9404249842a4a7c015800d001e018c7b6824923a206fc0e4918b2472014c930824923a2175c62f92810bea018c7b6805d253611ac04290610f861f0497287f9273a4a943a782af0196067c118826f035a0b14196517b886a0b0a62fd309272509262c9906108d64e7c94042158056003400780631eda07340ef81d923a2482c8c58053009e498485e8215250211ac830824b019508562e180631eda108c0ec918b03be482c0f09239039a47447518ea127f2183c830917b00b208541558085033e1f0c2f092e518be4a9210fd2a300c63db47518ea1043e402412493f523164ffc94f81cd03c2077c20b91d12472482c9fe9280a7ff4fd48c580631eda3a8c75085d703460684a00923903b6072490591d127e201fc9ff54018806018c7b690cb2416408c0e291d10c06188c18e81b2a197432c94d53ff8d064a04208928ea197018c7b6842721954fd60318f6d080607640df929f23a24fd4940807f0fed4fd60318f6d082a4a6a97dc07b27e109260318f6d1d463a849fa92810492418497d929f039a07840ef81d923a248e4905918b27fb01fc307917b27f70854155819ca5f7018c7b692fb231606fc8e8807f273f11a4984928ea5f7018c7b68ea31d42175c97d926108a64a3c341920b038a474403f93f0a5f710c41f1424980c63db401693f9253e092497d920b251e164c8e881bf00ba07248c580852472175c3e187c503464b9498382ad055e42f495293fb0e424a6c2c1939ea7f7365c930939d25354fe603c80631eda07340ef91d12416092c9fbc60f03694fd60318f6d1d463a84232928f08d6418497d929f039a07840ef81d923a248e4905918b00ee092c0d881b505be0b8c2cf81a303420aac1068358a5f70924341920a8493018c7b68ea31d4207140e891d1231601dc9f8421f80c63db410f918b037e47440e8920b03b24a7c2c9906125461a0c97d421f80c63db49fa9239043e47440e681c504914fd60318f6d03b60784124d20b253e085c6ca421fa546018c7b68ea31d42087c90581df253e4fc403f8077250211ac830421f843e085c0d086df0b3e1684152917b0492005c0d981f305c60d629a3d3470109087e155821ea753217c43e53238bc2068a839c281074a0bea838c51709d9408e1bc92c6a01f044406f500b808a01c49f84d958bae0682061c4a107b1018e09580c3201201046ca928100e6018c811929e843f087c0ce40639b2a4a040398063098a402c97791d080c7018c905900f038e4742807cd9525024474807906100c24a6c8398403086649841e285c327b60b149d49070a0e7365483992809b2b403c061900900824a6c9918d95272e47426cac0632416070c6ca532388064474266906100c24c8c94f85ed07e220fc97293f5251e10f4930882f20e14fd62339060a64741842208467251d403e06190090082447494d8063241601b4045840327ea474403393f7250213342fd83f1107e210c97288a1038648e409a90bd0376403c8c5929f265a10fc952932324c14fde031920b0872071c94f53f580da030c80480410126062c9fa9281079a183c9ed8029036a0e94143813705f54fd603682c92546030c80480410116100c049911d2536018c7518ea100d213342f983f110862284807929f27e2180c0da8251015e4d841bf8226a7e7133420683f08187030c83093f300da018c905808b008a462c0e78d94a7e7030c830806d00c6482c9f99281087210dc94f8689038e0b248e853f3a53644742018069099a4fcc94f85ed201e4e841f853f3887e1104930939388a64a3a807c063241607740e9923923164cb4952873b2725030e807911d026242f406a80351b2a021c044840300c6482c7518ea1039e462c9f9929f08724fc494080c323a14fce03181dd24154fc630185d727df0ad40da81a3115a06829ebc5e30345407e1a3822aa01f04dc031920b2472073c8c58045011601c40e191d080c7018c8e88071201e4f5c9f692612536107c9f7500f80c6474460792a3203e4184807846b25014fbe341929ea7db011c21e808aa7d7178c0d053e9899a4a6a807c06323a2303c9518071026242f49f490090082022c219843924c24a6c94f85e90b8620bc972889d201e18529f4c06323a24f6c1628071026242f480f9061011e00d49eb84371166022c2628047008a0464930918b223a0f140c08061268303549a0810ca7af018c8e88c0f2546)))) (q (q (ReplayFast.packedGroup 6 0x4f3464e8cdf113245f421b84531ccd22664ad8959279a327402288991b4152f69698d1491330d4c1a481bb03a637347448603036a10e444c825ea79b256c1a083530456256400a8013279a077c74453cd83a236842eb853106a60d240e281db1b9a386430181b5297a16ec31a82c9279952ce02980471b42074464e495b92b252cca5f94c52982116402394b912b6074c33b8e34a98b2564a5994bf2982531422c94b90cee074c64c54c588aa3242a60cc69008e011465b81d319b219dc4ad54bfa98252cc96981df19b217f466c8959002600541a0835304560d240e281d103b632e465b94bf036a175c2d893cca9832564a6081df08b238d402994c383a23672a60c1d12982020ca588145028e4c440e284591b6d53060ed94b30bfa25641a08353045606d4a6186652981530e33b84550011530600a8145028e4c442eb934d297a116470154bd869e14b40b494bca97f0d3c2968cb719b233042eb860302d216eca5ed4a30d4552ee064825ea97352e4029804718f152e664480451b1d52ce1a98349296652d6969825ea96752cca5a94b918f252c40ef81b50c063672a5cd4b5296652c40e881d3036a180c64c54b780b622baa5ad4b3296a32dc0e981bb19b24c5465c54b592b252cc02394b508b2363aa5ac04703a606ec22c8e35262a36daa59c147028a4c444ac8045296631a40e28cb9036a180c0ef8cd8a967116464481c51b6e06d430181df1c69529ea5994a719bd52ce0fe82011b41346668c8239046a374268cc5310a4e147c2968cf5046e3462a54c147028603424acc9591be632f4a548d85028a051c22a84591bce377c1e580290316169c6d783e3087a52ae0df8c80a95332f46f98145028e4c4422c8dde931305140a3898892b352ac1a08353045652a40a2814712b207fc1008cb7031252cc01454a588ce5292a59c20125a6190465c835306820d2428f8259195a08d497389d2931306840c485a5005125661a08353045652a4a5594b325a625624adc95b08aa1144662495b999a1164715495986a605141a48147028609644c4895b005252d44ac495b8286256ca5ac0c11a02116465654b386820d4c1158145028e0f2c4798028a96352c40dd81d118f952c66c081c518f152bea5781d3038e3602a57cd9d03763722a56c5a707c552ae1a08353045652a40a281471b9a52ac0148189295952ae1a08353045652a46e694ab295b06ec6d054ab8b4a0682a54c145028e062c01485a52952337ca5581a11b4152ae0fe88f6a95352a40ff88f6a9531694a54820111ed52a60d08cb6931305140a38989130e00a2a53c1ff196d52969698cac8da715441be86d28f5f132c3d793aaa9470abc0cf54a1814a0532a4fc3d1079a13aaa48c47b0a7202940a69401292152762ed85d90971526e2ba8705024213b2a4cc3830aaa520c97386b9291d20a640a8828a92f1da4317c62f0a65525624684baa9270adca3f54918a721182a47c64b0c8a16ea360c6c10da216eaa46c5ab0b3e1b6aa45c44b088a180497854898a52148c27654878aa61b14a4154858c56113aa41c3830eed512e2aa944aa8f70d7c134947aa9033c048c281cd225d51fe2f081a4a8fb0eb4130c6fd0ae61e1a12ec261068e0972a3dc1e5041151e6243881ea8ef19aca37547581ee12eaa39c8a904b551c62b7946f875a4bf2a36c6ab0d5a30f2a35c54d25cd51a630681b2a8cf1abc15040ed81da519624a80dea8c70ddc97354618a3213b2a2fc80d053d51762b99336a8b717740d047ff8cc21ffc10354558d8e0aea122d455048951662ee819ea8af1bfc3c354558fe22022a29c1a90481514613d8309053d513e2f085dd0ef5513632085450edd512e1c192e6a8930cd40fb829ea88f19ac9bb54458d8e1ddaa21c7090e1e5106326943f8c8e16eaa1bc381286d50f62a68776a87703ec25e5439902a1fb2a1bc54d284150d62ef83e2a86718240d9543180ee097aa17c1bf233150b63f3886282cb15a40608164a8570894a14c5dd0345509e24684eaa84b06a416a542380ee00a2a10c64f25cd507e9588470a6cf1d7c374827b26cd507630583f891bb03042b4875f0cbe11c442a88590f7620743f988dd02ca134c3c0541ba5ce506631b8460a82350442365417869a089aa0ac48d0971504e1e9902108ba0274114541190ae1e02a07c85f094d4d9e9b38780a81b0e7c12f540b85221982a04c27b0cc1501e148820aa80b0d9429f80a5029f039c0a754038c0606caa00c84f0fc54ffe30592f6a7fb17840cf53fb889e14ca9fcc4bd09724fd6028930ea7d3013c0ce53938bae067a9c3c07d07f54b76250803d25ba0f6299ec5d7008a068294fc439270d036e03a80da982b1b6c36a828118294a3e1d785770f0d4a062b78786a41701e48be51d18e764e0a7b6c67904550856252933c841b1eec43d4063841a0854164806323a10b2603b82c880c708540318f6d039a0714905929ea4c301f42765239805e1084061518b80960682106c0631eda08348e8918b039a4a7a435c5e32725136e43584daa31708548c5920b8cf2482a8c5c20d23a2018c0e28f6ca013013c804517b801a068a861c1b5115a0ad2830c04f0bc20adc0d14ea390ce135a318c04d07c10b8e2f1805307cd0b7e04b9174841b018c7b69061041a482c10a82df253e19dc94782e30c6207448c546319d46) (q (ReplayFast.packedGroup 6 0x2da432a802d031632e40d38cad1c4a119c71e4cad88a632b265bc22f005a062c5b48609028a051c1e6802901124c12656cb69113232b43388cd8995b00dc1178b69059232b4016818b028a051c65b804500520f342338cc8996f074c65b4b6996d21a324c4c045131132f60b48cbc96d308bc1a98349028e050c30194bb036922c619181190e0a0bea117d2d3116200dc44c8d1916d20d241a98259068222c41128141045e33364c380a5128d08be016822f197305140a383cb008e00a2117c03716d208bc458802d0a62149c28f852d295e333421c8cb91b753336a5785310a4e147c29687f729ae32e60dd934896d322c401b8cb9037632da117c22f25a62da49698d07116208bc0168037113233341a4835304b205140a380470052346447c4dc1957a02945754d07a5a60f2c683822e9a33346433894ae916308bc0168145028e06249888045005222c49698d0796d2333622984671a012da62338cac91630f3466484531c4917160c48045005108be9698dc1199a00b401b8353028a0d041a4814704b2341c11a88fd11f200a40228225001207f4571402d86a60d240a38143296a08bca528e491d5239ac016825b01a211ac683402da96a5294648822f1c9200b401b85c51162017c0a2814703a2076c0048e0d262244ec0b48e2b1ace39cc2058b68a94b08bca6594a708a6529466454a7a94e3892a65d4cb006e52d42e2822f1162226429881450a4e147c2968147262219c4a6781d12691533e23281d11b4900b60a28147299e4c4401654cb845e3234754846519413aa601b88990b8a52d433888b09c7b38f468082c91b6d3a9629383490ce24bf4752883d1d51432e0ed8e069163336464c8e63028a051c22990cb1c6908be2e28037116232641178147028a432e98894c2845f00dc2e294b51162398c64c8147028a0f34a65818b005200ac3078e35083a07446ce804f1a8a53646b7822f00b6035404287c12716432aa6cc4e529b14b6635c86a29163532ca5a85270a5a4b64a6d84e502d213b4a4588b0a9b74b64a5a803729b653740ed8cc0a9bb076c70684531c05536ea5a92d918d2536c64854cba99652d46488c69006e05140a394b12622536e2298c88a99752d401b8145028e0714a588cb91b824c44a6554d79b82532e2298db6a96b52d42e2895b193200dc293852d038a076ca658dc91c2a183c2728cbca96b17144ad94d106a60d2472894b529ad53660ed8e14a9af17144ad94d11d1a051c0a1846b01a23442016c02d006633126a0c21527763502a6ac1d103b6362aa69c31d057953463398898a99f00c40168cb6a927013ca4954cd802a16eaa65c1c503b637240b48e14a993249c27a891ea98f531c20584211c99531e71284151c5d171601b81df0b8a4e7401b54c1991a104c64a45c58b8a05140a393112982322420f8c94a98b029457154c1828e051498894b38856108c71754a788ce4b4c68053dd8b62194a2e2c03703be17126efc26915d5171664a8037028a051c2e28ddf19124c449cec1d318f1377e0ef80368b8b00dc3a085c49a5b017c1f845c583be07742e18c69190a00e40e981c718f231f42e2882f273a31c48308ca48b8b05a465485eb0af900de01b8def0b8a376c69681e1190134b601b8def0b8a376c6968189294d34b601b8def1bd617146ed889927ba52cc3a38145028e00a41e583cd1bbe378c2e18131025634b46ac84cd25b952ce02294a783ae36129eec41f27ba529a9e1c3cb079a111a2e2d4b3006e37bc44c8deb0b8a529c0968d59028a051c09b93c300520f2c1e68de3088e133452653c3a78637baa59c0371bde171409681450a4e051ca4f8029278706240c58d85038236ba2e2cdeb006e37bc293852d278636bc0b48dff2966356427685c50806104c4598de28b8b133c39785c5026e32022e2c5c5028a051c0ec8d852622013c6ef8d2d24724b6c9e954b3828a149c296814305cf0b9c09184e509d1529e201841f261e377a9eec0471bbd4f0e0e081cd1b0a01146404cbd89da4bc25e8c1d91b092da69a3888c8b8b170c2e28ddf00a636124acc4d514fd00de65e8145028e256401b80290796377c4ad8b68806f00dc6f5458f8d8a1dda01bcbd1190200dc9ee8de2806f226401b840d0cfa379a01bcbd1190232f40c48d85006e062c6d789590b1e22642e894a7106206f46ed93c31bbe114c9ce8de71bf611049c253c38b1e147c29693c3087e1d3c1f281350979529e0c58daf00d617ec0c48d85028a050c9a2884527560fc46ac8dff098a048c17581bd1bb52f460c48d85031606fc6d7458f828a051c2c74959913225645e853cd8b52194a5e8cddf197a19f45b4c4531bcd256e33e889892b322644ac843b0862379c6f184650ce237da4acc047190219f46f58de7084e379c6f585270a3e160c2c58b4091330d4c1a0822b12b222646f98cbd12b62da46ef4bcb8c06188a5b4c047190201446968deb00a6361410181410a4e14b40ec81d5037e4f346f78ddb1b5e05a489d86031bfe13b46ac82b5099e2da45e880e706362f2a9e6c0471902014c6c280510a3e14b41ee84bd03b207540df8def1bb636bc301938492b7226465e84591be522664ac834106a608ac4ad8cdf296638e49e68c9d008a529c6d088992982114c733844103a63a22a60ce5715d652fe2038e7a9133256c4ac94b31c72) (ReplayFast.packedGroup 6 0x15c2e28c9d00da01c4039806f1a2a373472b8d7329c639ec09881830bf6337c40c8d488b8b24542e28e88922b010c71c8039001a147c29681d903c2368470c85e303464e7ca6783e48b8b010c71c8039001a52a4733929b0d060d4c1a08df3045607446ca8da0808700e402b800d008617146f9891500e232740ef81d103b63a246d08e190bae52ec0d149158b8a24546f98dcd038a327248acdcd0b8a37cc021803906a6149c1a4852d00da01cc0378d1504b2395c6b98e7b09d608d42668be48b8b010c01c85270a5a171464e807300de395c6b98e7b09d6133459f45c580860f4c01c85270a3e14b42e28dcd00fe01ec72b8d73122a38640998e7b09d6352425d84cd094230e248ad4a91cce07843418e888b8b52a473381a70d0652ba021c043193a108473d4043807201cca5f8e568073537c7448e991c7200e420f8e7a8073539466f94df1d123a6471c85c525a6345404785c300720f141a983410282010c64e8dc1157a2454116804f0332352458880e701c60f6402c932a8087171474c8e390a3e539466f8353068205042968043008a39ec25d8d49045a12845c080a5179917169698e991c72539466f94df1d120d4c0a28341028e4aec20484231cae32741e6917d005217141168ccca57705140a392ba9d33539466f94df1d120d4c0a28341028e0f2c988822d29d200a49698e7b199a45f472b84132575333668a818b1b9a0d4c0a083491d32098c11f8ccca9d3051c0a293111b42537c744804703b23272a73c0a515c95396a6f8e890282051ca7094e50156085c6d081d927923272a72c041009632740ec8da0a9c701349af54e186a60d040a08147015a02c40258226a9bf52a473393091cae4b4c68a846b0cee3a62a6ec4151cf5536e2f985fb0bee3a646e68ea1049a4adaa6cc145028e062c03f8028a97b010405654a9a952395ca6c94bca95b536c6d054a9a95a3684a548cdf26be010464e94db837e07640ea8dcd1d1232f470c54d9a95a3684969806d193a01dc0df8dcc849f093c06654bd88ce3452a5dc03320120abc6a48e9d0de20852a56d4a919be012c9af54a9813a52b468a94a929b23732a54d4a9193a069ca568d15295e07146f994bd00f2395c23294baa97b52b4a5e54d9828e050c03b889929af092c06340d184960342a54d4ad295234522e2c145028e1712a56d4d7193a119c72b94ad08a638e2a56c073008e32e421994aca9af0274a6c94d7005a01fca6d54d7a9ae53641268ea929b7119c72b4cbda276180c293852d00fe32f2a6ccdcd295e07146f9867929af11a474c54d1a73e068ca67c2ad0979532e2018084a97719e474c54b58ad6058aa57cdcd039a3a22068c147028601dc0684cad9a321a0465654a980da4b4aa53d2a9166a2d6c3ca8b5ea5534aa459d879f16c54aa63cb8793166d34660a192a906a60d2468c802d00ee529612d80cca55332b4340802d001a0d4c68c834904be19f40a0851f0a5a050c0bf8481026e04cc987803709764aa46f78d111d1a38d46a28e77047212842108be2a5530d4c1a4825f2552077c67c52a9a5523aa45c752a9a552077c6fb52a988d6077c6f14ea980fe4fda739c5270a5a39be03f860f09ca32f2735c16909d939266d281d91d1938f69548ac49c572b7c5698d678f222b8269ec141028605fa68cc673195b0504293851f0286162c0bf4b8f971e36bc0ef8dc8971f07140e68dee96d30c941e148c783b636ca01bc02d001a320401b8c6d00ee231c1a08353195a231c016803718da01e46468671194219f42328c90918f00b401b8c6d1902326403b81c718f900de640802d16d2323403f8c7d006e071c64c4037990200b45b48c8d00fe01f41a480b706a6096463e8235006e060c63a8c69011e015c00683411a3217445c7822503460a3428f852d20120abc64a8c71097a329425180d5006a26fc46380ea9a3332040168b69191a01fc1a9800d068232b61158b8f9b2a52c25b4cc9516d2119c6484b69805a2da463e807b18ea1334293852d07d213ac6348c8106a60d040a18cad04723284339822b193a08040608b8e995b00b45b48c7d00f631d4293852d07d213ac6568d19099a31a46408353068208ac64e820115dd34661a980b7069219cc12f4cad805a01ec63a84cd0a4e14b41f484eb16052da605b8c81005a00341a983490a3e14b40d3823504b252c40e381c3193232142eb9009034631c41578ca5097a128c580422f8dfa13a201bcc7d03863212016c899005a08bc01b895b8bb6011c21e83e2806f256c01b8cad005a34640228b69006e07740e981371b1534665b4802d006e05140a3802903ba341e1e685270a3e14b4098812b026e12ec69884eb1aba380c7038e11094232de2668a5e96d300b465b8cb916d132de4ad8037195b06240c594ae96d32da4a68822e96d3256c016803711322da496983530692097c4ad8e8d29524fdc688846b1ca12da67468e3506a605141a4851f0a5a051c6e4825b046e52bc0e185dd008a068c70a8029265a0ab474884c11a8a12944e0495b92b608be44c8b69195a08bc3388e62845f00b4117818b197232b47158b690c1200dc44c81450a4e147c2968147056a32dc2ee8045034600a41e68e4903ba38340b4914d265a0ab418e8e731ace13cc7378d3d0982135439284a5189932de656803703a60022656ccb7045e))) (q (ReplayFast.packedGroup 6 0x1a044ad800d11b203445e6495b92b6326463e81cb19092f365e68cb7187238340f08e62996f38740f08e8c987311a468881e119f92f366488c6d08d23282504cbcd18f231f40de8c84843b05040a3821c93d328244f48c988f671ecc3fd4be59a2207646784a079ade07646a9495b92b6281a5e6cbcd03aa07246c04bcd9b6606fc6c54a5b9c2a07646c548b583c222d2504ca091b9206fc6ce4a09839a07646c04a079c2a07346d949e998fa070463c495b83c207246e448cb83ae078463c48b5993207546ce4899828e050ca6b421d843a02aa110c5dd044206822c9c12b026222d44658137028a149c296814712b62f34220843f087213ac503818b00e200a4504859300e214b428f84bb026e348c6b58d61094227a46ac802d039e22646a949e986820d3c4f44a0980e214b428f84bb026e0d041a78d391c9a38942508a5b13d3171450482b9052627a252dc5310a4e147c2968de3005a073c44c93488b2701c452d85931bd600b40e788991b35164e60785931cfe11ac6854a5b828e0514038818b005213344934a098b8a164c0844a078a4e14b4275813706920d3c17b8c3914b6070c16581bd14122f942668087140d2f9629885270a3e14b46f185c5269128266f585c51b35281e0a28147140e28240144a5b8a5a147c25d8145028e34a46e28dbb14b636da5e6c1371196256c2938349069e14b49cb808b05ee01b403984eb18722f346e28cf51b7613345f2867908d637425f2ccf50ba20d4c1a08349069e09646d781cf1b02068c15e86a5164a2c0c16782391d492f3661c85270a5a13ac09b834f06920bdc16581bd196e2f945e684cd164932de2e286791b2233c42358da4987335540e181bd1ab217146a94be59bd6070c6e24bcd9b76070c6f1495b979a4e5c4ad8db2979b38446988d5d028a149c28f852d028e10fc21c84bb1c0613ac7038a5b8942133452f8a5b010e00a24adcd5d00ce060c7088d310a4e14b4045806d00e633f42758e07099a17ec5e6895b1df63834660840d10312f367088d310a3e14b425d8e030942101c61c48cb801a010433f802c916b04dc45a804511962f3470a8d9d037a37225e6cbcd03ae072c6c04bcd9b1607046d948cb808a011c5e68be51aba34c4708800d008200b46078e1d0bd2011c701802b1196107c41893452716211470393f727b64bbc12582c5098a33f464ec061115d2f9600680450106075c6a98d272972170c6cd8747083e4b7426284cd25de36425e6c341069e0ae46a28e151b3a0a4c71a8d450a3e14b425d8e7709422c4a45ac137028a0d0428f834f0a5a051c45a8d451c2a2f342e282b91b3a06f41498dc9031601c465c80291c6a12ec73b84a113d12f3609b8e15179a37bc0e18dc8916b04dc45a8bcd17ca36bc0e58dda97cb07740e38db2979b01c44c4d35f00592456221808a916b04dc0a281470b8a22d40eb81c11b66062c0388cb91a0e00a245ac531028a149c28f852d028e354c6938d8b039636040c58071197200a425d8d8f079a527c6cd84a1196e4d2244cc2211311171602280438432516a01cd4a91cce00e420180431c7217146d0803f0b9e226464e8441086e39ec7448e570bda075c70c812f1ae6211441f92e5018604d46a448999cf6226472b80431c7217146d085cf0072100c45a8d73099a075470c81d11be6536c696883f25ca48e40998d48916b00e404188990086111c2e28da1037e07546e6913b1c312266a5685c5808638e401c84032952399c2e2800d0056012c022804f113232746a488b51cae10d473d8e89105e20ec3e481cd010a373402c93f70496345245ad4a91cce1714006804b113200e402283e900861a0c22345c5916a418401c84030b8a3a24a548e671cf610d472b8441193a017c45a8d49008638e425089150a5a147c25d85d70682068c1578e1917023a8434b92e70da92e0639987ae922b1c843a487af00c522d6a548e67007217147448441193a10d472b805f008638e40198e7b080622d474e45c58312010c71c80392952399c0a285270a3e14b40a385c5193a10dc73d8e57122a3a7425c849f1702021c09380291ae6527c65b4b81a952399c01c85c5193a39ec48a80431c7210dc72b85ed0b860624201814506820d3c0a38d49007a030c4189345108a35cc03780290b4a068c09782bc922b00e4a548e670b8a327421b8e571cf6010c71c85c308064cb470c874720c2352496e81cb099613346e68ea1118a35ca2e2c6110b8a395c1e694d9295d171602180830c2200e41f4844680af17849cf404397ca52a47338039085e395c21e8c9d00be10ec74485ed1cf6100c0a285270a3e14b40a380431b424c4402985e300ae3524a5781e100ee01ec70c8d151ae613ac9cf84cd10323a7425e84a314b1015e0218da10bc6014ca548e67007210f464e843b1d1207840d182ad1c31010ea548e67007210f464e843b03b23a2201cc039122a010c68a807900da2e02021c9150072010c6b9806f00fa2e02021c0431c7200e400680570b8a32740188da10bc60f8a2e2c03900e62f3472b81011b9a149c1a4834f0a5a04dc73d84eb1c320bdc26682cb1649015e01c85c5193a01cc72b83c7179a37340c180431c72015ca718cdf011e04dc0988e7b1c32352426682cb26812f96a718cde979b245401c807f00e22e0672b94dd193924560218e390072) (q (ReplayFast.packedGroup 6 0x1c0c2dd4c918352469a642c6210eb132068b98c7d8fe6231a63cc6650cd216ea465c39f11951896215862498eb0daca484c7186ca5122461c41f118503f636680fc98db177c1ef4c698bd24a9a62dc48d28e91d8603493f2818700f406146958ec21a52620c36b140d22661be889890330dbc40c4c3980ee4a925f2c5e129452f4621093ba842b00f410a4bcd86da51325dec5d703452236034888c8b9b177c2e64b8f80a64faa542c37728d5296e2aa948294b310fc9db48b380fe22ca503c547294127a62a38d99294103f614080fd29a5266e2b783a90f0d25be33580b492b73354668853292a34ccc0b048cb84e64b141e148c78a7e145245fc5170a4222d6366943a91331b1c3ba483b84b6097c0499422903315240a647fb8dfa1d523e6c6550d151f061d6866b0f091bc62b487870f060e1c32a941f02c51a4637d93ae865f0ebc2bb80b50f0e199c9d742db875e4dca163c38904d207941db8339058e090216cc2db065e0b620afc5692602057a312c5c327761cec2be45cd80a24f2a25bc60d05690d3e1a784b703be073481644b7a07a071481b434f9d9a3b3c0e38ed685cf3b340dd8eca8443406481681bf1d9d0876006930482b704ac276413b80ee4d5a068c01d26a50206217930e806300e4018808101a22e3c09d8103005a01fc04080d10276040c0168b8f00ee056c0ef8d111ca211ac2338e8d0ce6398a0adc08101a22e3c09d8103005a01dc6f18cf908d6119c6fb86731bcd04ee09d8bd11bdd04ee0ef94c281a302042c9803719023264081939c810319c406881030b2600dc040813b1bee076c70e413b8b2603440818037010200b40ad807f043a01dc235813a843b432c6f1413b99fa076c67c4081810204ec2e880d1020600b400681a30a4e0d2429686710e9a40a468c92fd06321c641fa84ea8103020409dc59301a2040c01b802d00f604b40ad408181a2040c016859306a60d240a1813b0c02180c2fe94a5010104ee0688103005a00346ca85d1034600740c4834f0a5a04ec15786a3287d056e0ad88c71b5d056e0e281c91bb504ee1a7852d01a2040c016800d1b2a174400e85930312191c2dd86a320c204e2081c04b044103462c985270692040c09d8c8118f2073c642913b043a19c4650815b25fa32a463a85270a5a13b40688c94843b164c0e78c8518ea149c1a4851f0a5a1d342768c9519521e1c267867d0ce232442c58ca10b061dfc62d413b8b26040c293852d02763614a6a913b1aa608743a684ed1b3636ac2678d9b0a4e147c33e86210012162c21385831881087689d8d530a4e0d24296867102b6369497e8dab09da03446cd413b83aa07446ed86710276056e1a98349256e50c40b4413b8692149c33892fd1bee44ec6ac81810c06062c2e8834f0a5a37fc65e813b0be21dfc6f184f31bf61a8c1e384d50d26173439186eb151218942dd413b9bfe44ec6ac85270a5a1d3c3388df71bd613b4068c4cf01a1040ea588daf29563612018c0390cfe00c2068c77f0d21010e0298042806300e42c98145028622d401881910bba010c10c804f294600340158053033e0a3406881032972326464a8c71194a170c20f80c309421cec41b87d1260e22dc9e287fb18ea1a4c65482eb261a048a081c13b0206056c0968d6e82b707340968d54827739dc0e68dc48207040c6a28e911c6a172c0ad4103839a52cc6948dd5027636da068c0390062177410c819f051a22d4a51804300a6013c25f802b001a012c0c882650b26149c1a4852d05ce03440b488d90f1613b410e84b7020634446858ceb1a3a3404a59813b82764eea25bcd6f1ac2348c6b58d7d1af21cbc2e1923909421a4c9ec410380b2040c73b8e2f1d0652cc3788d408207040c2678e951c8a35442e1815ba47204ee45f93c4820704ec0a08143020606140c3899b12a225bc542836b02b61d7c3ff41038206354425b8ce88207016425f81430f8235146a68d35196252cc2f5872f2776127c46483c5011e20ec5de81030f691f0625b8cd919ca3314a59872f27761a4c3d944b780b2023c8638e351c8252cc8e8932101090876293852d09da00aca5c8c9518e231a463a8c6d19520f149e284a101aa023c03084cf0f9a29643d24031916a164c4f4803118f232640c0859305ce31d40688c6d00c2325410e8593192a0b9c63a8527069214b40b488d90f1632a42768ca1099e1dfc5ac421d801a01fc10e8c8d298231a42f68819026631c2018c8b50b2627a41738a07096e00c403f8e5100ee2f9423586751c9100c645a859313d20b9c50384b71b3a00c473b805b0a4e14b40b48e9509da22643e08085080610544598e5091334d1497192ef1ca10b9e0a285270a5a050c03d88c505cd12de0ec859313d222d425b800d11b2392444c8e731b212266235889919e112de02d81d91b36164c4f488b5119612dc693802f079610ac29885270a3e14b4a6c93490bda4d1c42244b78bb60f2c6cd842b031614c40a285270a3e14b40a3805129b200a49a4807b0bda354c266884510824c1c1f38499096e143439d8da8919707646cd89e91b1e232c0998d269197076429885270a3e14b441784a1106220dc9a29307119636ac0b492b700fe01dc126934917ca11ac72448cb88564b8c3978d910a1a13942678d52916b164c4ad88cb116a296a465cc85119632624adc5930086) (ReplayFast.packedGroup 6 0x3c7c79084131e3553be3528750a9db1bdc3809440846708cc169469d8c161a72a75c7eb29d307941b287aca9cb0da43b745798262055a148c5790a65081e40087ad0522081aa71c30519f1537e1c08358a8b70c14a2d42a186ce0a84a2654dd8042006c06354db8dfa4e62a6cc31f2579314e3568c52a8130e44a045467872209ec3f252d786ce513496b94668d431a8424a828aa8bf0cac1e14c178c9e508c3ba4bef982e2fcca2f8bee982f5364a2f8c16a9b330b41848c08a9af0a2417c429f84f60a7a0dbc1b70eb5535631b86a50edd4afe13d8305257d534e3828758a73b4e7454854c386420f0a2c7c5510b1d0a8607382a0a983032c0b5545f860a0c346004c178626305a40dd45f103552fe0108013015552ee19f813aa973044c16d42a383220a8aa5ac6970e2d52ce31b9462a96315443bb54af86ee1ddaa56c6c30ee552ae30085baa9531b143ad54a58d8a1dca986c3a72619281e34b948d0e2d1ed613d87e5140d07de32a868681cb07dc33040e381c603943da42d585aa1e040d386551195528e11394a180962ef2454c2890d7645e2123c2471151527e02281a29b6f1c1408c8db6a923175c11454838cfe1d629a4c397269151d63528754a8b7516c441546781ce519aa35d42528b720a41db54578d921d6aa26c3670a86039c0a54cb7872632daa24c59f0dad1e2ea3494330f154f5e02993d6a87f1f84406829ca873041c2b282d72872058295fc3b7257e0a7aa1dc5d30dad50c6a188bef06223022a18c30706162fca150d2d7054150be36485ba9d2b15241b78e951031508e115822727ef012c99146b78042004c05646b38096012415c45918d6e164435953f38d8e4c429f5cfdb0e823f729f1c2bd009e0aea8c5c15123154f8600b800d015d4f662b5839b02c14f2e1cd94b4a77b09cc5b453bb994e1db464f53b787e611229d7c389076d4e7e2eb85d3057d4e765178791152d4dce0c6818b04b54d868ef913504063f029afd43905a504ee12f813b04b51af61ca85670dd21e020d7c2810d961af40d7411f8ed24ef208dc11f023600a297ac37125e94d4e12f82590c120ad2706c37d2889318e6318e0c9cc74b242aa81412896353431480b49b1704046c546a78d4e1e9a706cc651c1a30ba631ce6318c54d26955880502ba090408081a705ed462e9a0918b05714d1e1d49456a6830ae42f082bc98c7318c6184e638f22398a19cc7f10671351615d85dd1a894cce46f87809b1f363c104532b8dfe0bea990c85308e14c46310875aa61b15d4090816aa5df182c38b52d39bc61f72968cd8f04094b160eb91989d2b1f9c74a52bd87460f0a95dcf071de2075c78852b3827a1f92953c5210a2e12ea952c52b0a3a12ea91cc6e712a3121c2b28950a3a3474489f942f1e4147468e881cd03b24482154c34d0552089a6a6c763251e02d42bb86051a99474677981c11e0945be1cf826f078539461d18e50a197193c34344b789de01c425b50c783b6077c0e291a8a07b070c7844ecf86de4aca752c6170eb13a8624986f70d7a352274ec57328dd3a6614082f69d2b23543b74e91815a0892746ce89190e077464d4e89990637740f08df09d0737746d881c9190539fe036808b001e031a73dc4970a650a9e15383589ce704ac17d4e678cbe1e02731c78d1859395e14086ff05f1394613a83c29c9b18dca704e4980e24f8a722c07105690b76a1c82dc9c831bfc9474e39a8d243240d8807b09dd38961be86c71132192c6a24e1d8d9a03ec15f4e198dc219543c04e0d8f2a3182703c6370ee9380e17d811302fd37fe31084489bf719549bb4df78d8e296a6f9c64f11310cbe05a8663065d37be8228741208537ae327944a978705b45e14d4da57a4cba672c3af0aee50cc6a68ce49bcf0d1c1164de3a55645ca6edc96f02fd37569cd84ee9ba3045c1fa84ee9b9b04ac16d817e9aab09c40f383ad0cd635543e04dc98616282a6ddc459241d36de17e8ea90f9536ce3b481eb06b1066e1bc819b0d960aea6d7c06d011536ae9bc81569b531af415e4da5835240ba6d0c6cb0c3a1d6a6ced2ad02c13606408880503520c2c6c04d9b891a4dea11ec335047a0b526c8d47b1b1f200c3f142c78fde4aac3f88807104a0b1a6c5c0b705b53606a128335048135f60cc93609af304ac2234d738d261c943d94d6f80f606d26b0c6d50579357631086ff0eb1356618583b69aab4b443068d289aa7121c4634d5183ce34a26a6c1b9112e01dc16d4d27869a0cfc1a98d269a930a1435147b38f6608526a2c2bb057a013c0d04d418d961d6a69cc2850d7a4c9a69accf11a5a0f9a698c6cb0ea509168b983970489337e3878cde9a5b33c4006804725e21122694c25b1a32097a693d2c927c20d625d5c38d07122eaa5ecc38b17b1348e03c84469a3b01dc0b44d1980ee0ad268ac6210d192f661c48bd89a230eb49794d0b820e0572683c5a30b3e1c6a652cca5058134061ac92c903d616ea674c37919d133f60cd822899f34ab41db4cf5809a0f9a678c44b088601cc9784ceb80e206c2674c227054b0a941ac4ce58aee0ebc3c54cdf8e1216ea66ac79b180133462b28162999b0e340b14cc58cd609c43434cc184ee1a3a65ec1eb0c69318e3cd8c629973012c8b74cb7820e32c62b28160995303ec25f41af8b7632840d782f8994b0d341164ca18df2))))) (q (q (q (ReplayFast.packedGroup 6 0x3f2c0e68fb0abcf077c33b80b117ca07147dd55e58bbe56d2aecc8510fce31025f2c0b10cee19cc33d848127362f92803c2572bb12f96af290031f963fc40e881db1f523f748108be51fce401c205876d278e2d12af2c1d903be07847e08f9d1f8a2f9481085ed1fa23f0c3128fc8abc70c9c98155e1899617dc37755df8e924dc2aeec2ad0dbd05761c6835d04f60edc0ae8824a66715ac1cc91730cbe1fc4999544586fa1534a2255db806617241ec53f7855e4fda6e4cdc9145d57660b980ccabaf085c5c755d5899a14329a8c5fb26a1574e01f8196aba3478424f91d4ab9f0fac7a25231a46248b2ae6c33b067a139c45982f6ab9706f478655c99e32101c78d4f299e4e101c7944f099e16101c7844ef79dee101c77c55c78816457aae2c56d284d570e2a590bf09715706ae08f011e6206f478955c1ab8207540e4912eab83454c0df91aaab7f01c40da55bd91661c149ed52318eda48c2addcf5d0eda3d82adcc8690b0956de1bb8774896717c425955b58a964abaad9c32b262156c676793bf02c156be140831b049156b63cb8ac8ab571b8c94655a9875a1e12ad3c60107f15466060941ea2f70d9c0a541b1836606c42cf917a9caf0c7472b50cb84ea432a6aec31d1ab94dce1c095189a170e4c68540fd86f603f29b3c353006218dc1a0822a90774dcc41d4395872a4d9a46ec39b11b9232639388c893d30dac4f440f187ba03c4014556d872a2f4aab4d5692ad9569638284e8a4070e3c1c5838917b9417679b841b1eb540ee8e3903520ba08dc81d51c7a38e480c8cb55a386d60532ad0c1190f95567e52f8a4d09ea2922807c60b0e3d38761948e1c94bf13ec2808a5e8fb7062c3ed40ef81de403a81ed03d23420714793503d83b640f2acecf19232207248ea4bc18aba157c2ac8bc0ab37177c1f355998aba157c5705563aac62b32acbc60f0b752fa65f384f517d1565646284e8ab2707640df91c083e307c431a55919e4e1024794558fa426102c90f5577aaee47fc78f81e123b5329665283e0ab1b55fcac0cf372b023d6aac5c34506760aea00fc01f002202baac1c1892b0535f61bc82271afa08aaac4c5550ef5561e479826711f1505e8e882a51be2320c746c1cd1b613a267468e88892302b40cc94170d6503c624880f0a333108c9244e8d9d1a076c0ef8e16a18f431c8cc558586c20532abfd57f24a2102c9375583831a089aac0c4091e8955fe20b8423247955f62ee8652a01f1254807557b8f7a310274cc1191d3155e681083df22ce177c15f5577aaee076c0ee8f5aaaef3cb40ef922aa32b3c740e49194aaeb174c2eb82ba985314ec29b8c28aae743bc91982d1234d55c657b8b0b04d22cea652c05319490aa61bc82a8aadf0dac13689e8aadb44f48cb81bf1e3d431e863956d038e0774783556da18e3c440e18f2ea7bb168c9ee556b8c960f9aab4d5691e1e06ec77e556983a20714895556787c6004c2dd428385020ea417b40f1850603c2ab2c5a70b6a194a807c283201d4f362cf93ccaac72bec65b8b02aac32b2c1368ad2aabf0d148bc555d971e12ec15b84b8aab72cbc1358afe9a030de4680555990ba129aaabc4930e0e13b25c3c53b0a7a14dc5c34dbb9b7648a2aaac6411d29554e3ef8c40aaa3498c94284171ea1553e2ed83de99eb176c67a4bad868a0cec1604ba5975a2e92aa6c3a90e12535aaa5d4e1005955260168532aa8f01cc95dc045011545463f48160855701146d742a585560a926c6c7650502363277fceff2a8a45440e081d92575551677f81e103964aea8a8cef5039a448a77fceff22a206f40ea92baa2a346a40df8f2e9dff454489681c91dfd550eaa195450382076478755459dfa07348955543a2fe3d6c0df91c2aa83177c36a4ca586f201340288ca4aa6f54dc5695535869a0cfc1605199aa6a463c8cc81e11e0954d6a9a8f2103963c5aa9ac1cd03924772615d5351856140c612553f8bae40a2a98ccb7163d54aea98952aaa7b140c5a4552baa562bf28e3c239046a471a901c23f240554ee2d5859f0da901d603a806d027154e6566826b15a554de565826915992ede7e4820322792eb618b830b17592e965db830f174950961c89424aa6b13f427a8c26aa670af434b8d61a6823582a98c26b04da2b8aa97c35f06c62bd2a96c55909ad1c6e2db85ad0e3554ae1338ae8aa535134a93d3bf196d549600c800d01fd05761cb813f02b950be35d942eaa4716dc2d286daa94b1544a525155a2aa1dfc8ac407b80f613aaa90c51f296600c2a6ec55126761dda9b6c0e7287e513211dc6ad0541057695588110cc2057411d82d2a2af064c8ab4c538bc21b5a5fdcbfb18a6300a5fdc6ab17f5316e2a98c5a9bdf37bc3a2936ca08b537482285ba9cc70ebc0a087650706398aa2dc38928b5547e09b91d0aa3b003c00680c8a99b0c4418a8c2ca08b034401180c6a03740bc80d81c12089015e02b85e12999546e1458358aa331944a8bc6c30ee954569fe94590ee5544e89e8741227d50e61c9830704f650e2a88c31f0785543e13d950d872650e2a85c55125cd053e1b38543029d54262a884b8aa0f176436e55058d9a0922a81c137088d540609b8758a9ff07047a94bfb8d522feaa7ed3fd28b21dd2a7dc37729870e74a6154f984f60a82a7bc3770b1d53d63708750a9e71bdc24984e8a9e3) (q (ReplayFast.packedGroup 6 0x175c60d8683123e18845eb8c231f9a38cc7428d651a8640240ed8e129acb08544189345111a35946b64fcd86021a0c48f80d10c42175c5eb8c231836132c971883f10824b9498381db1f9a1c9c5e893831c0a402469b4fcd81a2247c18086e10d0618842eb8bd71846076c971883f25ca306c7218e211f9a40242508d4e9f9b576c33e8c0a984714ac28e84b90a4a0fa437084e91bc237b46118dfc9d07127c6264d65838a076c6e3913b1c25247e18086210d06034448f83e90ece14943b2852b1bc2391c45581c51b71247e295851d0bae2f5c25c868301a20fa43b487670a4a1d940c48d650bfe22ac2dd8e83123e375c0e28dfc9d0737b40e28dc6923f127c48f4d65860214ac28e85d717ae12e40c48e871d5a127c30c87690ece16ec39b8a6a981714ac28e84b90a4a0fa42748e9f1c7639f4611806297af1d9c3b19061254a1b52396c45912b50c06068872d0d0619f404183010c0617fc30b8bd71bea3a0c7008fcd2bce37f25ebc5ff0c0607140ed8dcf1bb236d47e695e71bad0c062eb8c1b0ed21d9c1a1834b0ec61d940c485bb0c460c045298a5729420ca41e1879114451cb62eb867701a2306c3b487670ec606243418df90cfa3a6c0e281db1ba6387c30193850b763a9c3b68a528603175c3b483550ece0d0c0c485bb0cfa005411581a081a319f4068872d193d03462eb83e90ed20d543b383430a4a0d2c1a8852b008a110433b82ab011601bc7ba826301a21a0c2ff861709e60c0409b83c317ae36c47008c0b1bb9308e24f872709963132396cc8b0bae306c3b487670a3a1d8c3b281890d0619dc651845918d652843968cab0bfe16ec6119061107a1d24a4a86d498471d8c65393bb14a618845508737192d1cb66458c1b0a3a1d8c3b2852b0efe1cb480482af098231cc65393bb094a3162396cc8306860d2c3b28c8707861cb41da8c230c4230d260dc4031836359481090069f9b1dfc3b187650e461db430b8c669acb306c0228d65177a4f5c8018fcd1ca9400e60d8d6527ae01145de900308125802801cfcd1c6d359660d84031aca4084afc4d6586964aec036806f00e2007460d876906aa1d9c1a88189299e34146df8d65200639542eb86830b7609646f285ff046a0c0472f82d115f5400e95d8c1b00e236fc0e59002a99f4aec03896030826400c0e58dc6a007306c201851d0a563f34801886b265a533ab01d2bb00da580c341867b1a2611ac7475603a5760d2c036852500de01c460d83550a560964b0196050bfe17f4279813717ae37e42358cfa97af0d2c1a8830117ae355c0e18d5e97af2f5c67b81c319fd2f5eb038db51bb2374c26a82cf04722f5ab03c46b0386387ab02cdf1026e372c0e18e16ac074aec00e87690ece062475785bb0bae38dcb00c4071cf14aee20192baabf357e4b008e4f080a3982b00c419080e392aafcce291c5a10347194c1b8806306caa395f8abff0d541a1819d0346177411555fdabe606242f195971b9607146f84c1babfa57cc60d8e3708064082afecc1b08060734810939b1b711a7634e8e86abf71a046f055f99836100c8108c8aabef072c6434c1b9836108c201841f2a8e325aafacc7f038e320a60dd5f31836326c2019546abe706242eb93a4a95719eca5555f18e76384a3d4c4770c1e01fc3d455978ed21d9c1e69596a5df1d9c3b292eeabdf102410a55e78ece1d8caf355ed9c861cec71955e99cba1c9472f55e7855e314aa55c76906aa0d2c3b286072416096433753a58ed21d9c1e694aaa6d7012c10b936a983b072c6e74c1b884239e2605c2cd0ec61d943968c0b18361e4460e5007a00e325c727840b1c65401e8038c8b082a38a2803c4070842323a801ce130826382a7e6cfcd0812104c7194fcd9c9e107c7144fbd825635c27d4ce0b00d636d27c7cdc300d6392a75ac7310e5e384a757c7690ece06241e585e30b752f962f685ef1b7d06de2e185c11c850196240867b0ce619dc0588be500ca400c7e58ebf256a3fc40db8fa903fe2bac0588fa91d6a011c7578fe69d6b3ad49cb8fba9d6b06ec7e541b79f9612040db4eaf880e3fe20dbcf751f76070c09b8fdc80cb2f940588481036e3e3c0328eaf1d76104c75e406597ca02c47c781b70902019475d8eafa7360bd60e38eb480cb2f9405886731f1e3b042df81b70cee17b47de8eaf038e019475a86091d7a1d0430a889b268a0fc442293ab098a3acc76381b905ea19ac38c871f025a4c7a7decbe501623e3c0db81c7200e3ad27c7cfcd09024ad40588be5036e19cc7c792b51f7a40840e981c71f353ef67de840908263f927decfe3083e3fba7c7c0b11f1e071c7de4f8f9f1e071c7da4f8f8bda16fc0e38f8f274a3ee27c7c12b1f7221147c74fcd89024ad40588be5036e19cc7ba8fcd2bce17b40e98fab0b7e3e9c3a0861511364d14422812b1f19579e7ba81d31f453f360388fcd0826107c9f68fe29f9b01c47f7840927da3f927c8c1ff1f4d3dd603892ba836f19ec2408eb7256a3f14af3867b09024ad47e286770ce63f342df8f911f62401c7ba80652bd23f2430485ed0e82185444d934507e24eac2628fd30372225417a866b036e1c62af4c5ed2bd93e46af48fc9256a3f142f787410c2a226c9a2884502563e42af6cf911f921d04af5d3a3108957a695a8fc52bcf104c7e44be5816219dc33d8be52bce) (ReplayFast.packedGroup 6 0xb2461e804b189a36c40ef8bf518fd313602580c307d207340e38bf5190530f665f81c7197530ee12686090cdd30e66898cfb038e33da611c8bd08ca308c74d810308a6338a611c45111792f5e1468d72917b030c7168bd71c6e22f471d8671184522f60618e2d117a308e2328e3e917b308c31b8bd71c6e175c3b483550ece0d0c0c485fd0b7600540d08f6d17ae38dc2eb82c91b7232e46f081c5038622f2611c0c31c5a119c6814bff839a36e210cc7690ec6177410c865297eb01b448a4bd7818638b423284671c7e340c1648db90396073445ece05026e322a45cd2a50ece1d8c36a86dd0e421d243a7828d1cc239d470784a1036d22ae73e810312b521163b487670312175c30c85ba8e5b3a7c0818ce68d4f03d4058458d8c42110a068c45108a6033e6a581031969030e39680d118361d9c3b180c3019e38dc64d805f0b1a1a9c2f09061254a351c36e84a1055e04e43d78e171d2e07244628dca8d4f163406880cf1c6e030c64d872d07d2111c60d851d0ec614ac25c8e93093e2f4461e8831106e4d1498392e32baa3a5c6b888c51b9607146f886810eda3a2a2c6c0d1019e38dc39683e90186111c60d851d0ec614ac390830109723a4ca36873f093e1c9c5fa8e171d2e0ab43538d46819f030c39683e90ece14943b2852b019e1c8439d872f0602329c75681cd1156375a180c5e117ad033e2f680c30e5a306c0678c8b039a077c6dc8de10cf61a0471f8e3b18d2226c9a292e3108a391c4628d62819f033c2f680d10e5a030c3b387630b1a0c04440c5e120c21f4615792a50db90c06068872d018617b4067858d0b86306c18085dd0d02317c3e88ca718e615f62be82148fa3077c3128dfc86031cb4295851d0972034406183e9088e306c18087d1194e077c6fe47d18fa2172e64f81df1be90c0639685ed01860c0474f8625193d0c06396852b0a3a12e406880c307d2111c2e588810602329a440cc1b0fa31d8c3abc49f0eda30f22e5c72d0a56147425c80d107d2111c60d87630cf6172c653849f277630f22e5c5cb1d4e11642358ce71872347a2e5c5ed0c4916367448c870d023f342c686251c4116362f08cb908b2330a067c5ed01a21cb40618c1b060607840e581dd0e8e3a246458c7f2006033c2f08cb908b231aa067cc8b06060fa4223851d0a5612e4653849f219e30ec63b88c50ead030e39680d11836011406185e120c22f5c99681a10b1a033c2e58d3303ba34bc34082171a96116465a40cf9836034439680c320c217845eb932d0b1a17b43908e0518ae072c0ee8db91bc2303c71f8c6911364d14422846b1ac6340c12580ce8b97306c068872d018641842f08bd70b1a17b439085c3117916363908e371a8e12840958d71099a433c2c692dc836f132c45c8b8081871cb40688c1b0a3a14ac25c81b71c6e3a4c0618fbd1c2e1cfc2e584cd25ba04c46a340c3893e172c1f48c1b0a4a1d8c29581351a8e030c41b87d1260e04bc2758d71099a4f4c9e286ab189d06de3968c1b0bda06dc4408e4317fe21146bd812f11021cb460d85ed036e390c5ff88451af638840e581dd1bae37f44628681181e3a7c6878ea697ff306c41f884325ca22840618d4f026a38840e581dd0e8e375c6fe8681181e3a7c6348ea6910306dc2f6872d18361cecaf588810e5a1cec0db8bff0256302e6ab81cb1abd2ffe2f6872d18362ffc0978135117a34925ffc12f1ac52206396873b036e17b4295851d0972034460d8c5917fe211442088811816127c2518e471a6e1a4caf082c5059e3914702859f18bd302e266852507d214ac274875118992ffe29283e90e5a14ac28e84b9036e3164274873b01a2302c0978d7f09961d443b18c5d189a1abc24f84a317fe0ab469b4c0b8e5a14ac28e84b9036e316439d80d10eae350c0ee8c0b1845350e29283e90a5613a47118d431c09308e6118e009817034439687570a4a0fa429584e90e76147425c8681181e302c6878eab1c7e350e2658e829a1f01141a1835108d6343c09382bd034606742cf8217106632bc22c8d029a1f0d2c1a882fb19da092c6754c598bda1cb460d88950c1a231462c88451abe07746ad8c0f106635dc2358cec98b31cb439d85ed18364e8a62bce051c760774afd472d8e5a350c6b28e131d0e07840e581dd192e371c6f6860d181e20cc740846b1a1d1fe697085848d4f38dc2e592bb1b9601ac2fd8183078e14743b187650a5603842528215098220c43fc93451d6a4d4430284c51d1e1c6416281ad0cbe196462b86a718b14aee3b387650c1a0ba438b4eb58ece1d9438a8717098a0ba49a88dca9a871cb40688e791d0e17b49ef8e851c6639e460d8eb52576350c9c18c96a7bf1d2caf35383855a4fa40e681df1b8e37b413892b6a57738cc60d932d1d0a3ad409a8d429d6b170c10a92e5113a35e639a86148e5b17dc0688c1b1cf238cc2e1872d1ada223442188a127bd1cb671980d11cf235e495d8c970a5e149428e852b039a077c6e38ded229a1a042cf8e7d19721cb26bcc5f701a20fa460d8e331cf2384c75a85c3039618546e3889b268a22346b68d7903c23dd464b52bb9c66170c2fb8c1b265a3a143928615113a226c97293452bde22346a181271ad9400e64f86811905317e0278c5e9f9b386c0f08c9e9acb034473c491f8e521c8c7494301839a375a068c30101a2))) (q (ReplayFast.packedGroup 6 0x4c1c85e850c83ef030c02b95f3026a07dc74786271c6e17244408e931cf22f4424f8835106e228c45b876d0e6e190c2c8845903ea0a3436f8cdc83ef04d4af98e370186015c1e687690ece14743b1852b0312181c2dd85e11d2612e473c849f0eda2d3a09ac0c300ee07dc09a8e291c7e15f433d8c8b03be378209ac1f7018618943088077026a165472d8e0b03ba226a2cac57d194619ec7444135826a15f4651867b19061f442ca41359102015c2df80771836323c72e813525ca2274727873b0c2a17ac5f288951cbd189630880c300ae01dc60d80830c4a22344408756913719ec6f247579cba14743b1852b1c9e111c25c8756911b01dc44d462583ee030c446888111723a9c45d8dd30bde189245dd3db05d23aac2f586258c4a3a0245cc67b0fa2077c746488d83ee030c446867b03c2387a446c083055b184474441f7818618440fb888d11723a2406181f711720ab444685e900ae22ec45e92e5119207847028e131c4220bc8308d329193030c02b81f7055a22e42f4888d117622f497281e11c0a2f4470948bd8bd216fc60d8189113a18540e681e11b6a565c2f095f11c4122ee02b85bf1836321c45d889d0c2a1d1c64b48bb9916015c31b935908b231ac10b8cb90dbe178464b828d194e1d1c24f93bb0b2122e6156888d0bd2015c60d88b9113a4b9445d88810fa223246458ca708b2085463588bd18e5232644092e500ae306c0e68db91bae116410a8cbb1a5622f610b95dc91031d9c3b188809177320c3e88e8c9173015c2df8c1b0c2a1c84af388b90e6a329c75681cd2576375a45cc7212bce184448f42ad911a17a402b85bf00ee306c7148de5191e226c15692e5113a073430a8dbf0e424aecaf395e8855b306c22c8ccb042e4fdc36f8e5d055a085469d489b83c2382a446c05700ee306c2be8e291bca393c4468e0b0e8e31a444e92e526b211644178ccb1a76085c83086df1cba0a3424f9170911b015c03b8c1b265a04d472e92e50e7622746344845808a195460d835506963dd46d78dbf1a0a098c11f8afe8fa314942958e6e83ef030c02b86110c6e09940fb413580ee38a460d932d1cba085409a8d3a80af01dc60d80571c5239642ee86811bca19f472a87d1191e01140d1828d03ba071c7058dbf112a4cb41568e5f1cba35cc69d47d18cfa395434086ef83be379202bc1892be6015c74585dd0d02565c6f88dcb038a172e2be8c9a80af0f343b487670312015c30385bb0bba19ec2e586a7a73652aa02bc6a70d0238ec74d85e90d0215f464f803318361da43b381891f9a07346e7860f27b6453402b82c505d235d474f80631cfa133c46446a783121a9cacb85dd2736172e21b85ca8d4f16546d881cd0afa400a2cac1c703be31fc2bec4372a8d030e03b81891c9657cc73280c31cd2177410c95971bd2071c6e140c38b2a38b403b8e4b2be618dc06184592546333a061c0771c9657cc73280c3108a383a061c0771c9657cc73286a71ce2030c71685c3183615f46e193db09ca0b141748d691cea1a4c2f58615113622ec37784cf1cc115f603b8e4b0d4e39c4716857d2be639940e68135192515f6af98e650bde030c2e18c1b0afa34fa353c0771c9657cc73287670ec606242f090612b2e1f446e181cb1c1d16562ca8ccf0f661a9c734484583ba07840e58de91926303c6e147b38ed21d8cabe46a788b238b22cac0771c9657cc7328e2d1836012c36f81a1051a178473880c30d4e0ab469f84f38b8608543d992e50b2a4f52061c73b1cc101de06188bd17ea01dc73285c309e639c444688451172333c36f86a7055a34fcaf792e5113a17b460d8d788d4f012c0d086df06860d4435393409173030c45e8bf500ee39942798e71111a1164734488d9836040c2ee82191bd2077c0ee81c71926383c6e18045112a317caff8e7517ae34fa422c8bd01862fd47348c23018601dc9518bf5018622f403b8e6509e639c42e185ed1836211466782171bd2077c0ee81c71926383c6e188950c1239d48a687251ad218549d0888c908b2fd406180771cca1da41aa83430eca02741158c3b1b8607340e58c93026e383a279c5e109e637a410c8cb9184639a2279c1df03ba324c9968e0e80ef2fd445e80c31836175c03b9061117234fa03bc0c317ea306c2eb8a3f0ce239b410c846b1a121da41f487670a4a14ac0c48e71108a180c03b82b50b7600540d189c11a3a44ec18e8e751ad213cc3918958938337a41a1834b1c1e0f0c1da87391872288a422cbf5018639c451f86711cda08646f488bd18360d541a5851d0a56370c12d82370386383c8048d3f098212945f189c1108928fe5fa80c31cd222f42eb8a3f1972308e22c8cce947f030c3458bf5018639a42eb8c1b0ed20d543b3834306961d8c3b281890bfa16ec00a8d950cf237a41158c231c1e0f0c1da8a3f144629143c68c398c4228e2611cbf5117a030c28e87630a5640249fb8d3f098239c42528a718eda29c25fac8bd18462fd433884510cf237d461e82c91b9e07140e18c9f026e386a5fac8bd08a2114c5fa8e8b020633725facc4d184622f42298bf51872040c2338cae9873308c62688bd08a62fd42338c38989b22f42288453043233849b58c3d88ce345a61cc5ed1836345c61c8cfb0c12077c0ee8c6f19fe2254996914d1a42347c6768725276222325fac0c307d2) (q (ReplayFast.packedGroup 6 0x4d612480d100ae4f5c60d87630eca21ac366813480df0d5c180805727ae03441578053183614941a5851d06a214ac21e82ab1eea551c045886b116a01bca1382f7181605ac6218c11020e2e9a1abc24900ae4f5c60d851d0ec61d942958357087a21ac45a813486af0c0402b93d701a20abc75785e303120d5c27995f32b2e130464d44f3991e143472a43578602015c9eb80d1055e4184757876706861d8c1a8835710d6358421d84f3262e372a279c1c919350d5e180810300ae4f5c06890611d5e0a3460d84990d9a0d5c21d8d47193606dc74b860d098307246e543578492306c3b1876502690c06081805727ae03441578eaf18360d5c64383011c2e57cc2ff8603087614347118fa910d612643d743578206015c9eb80d1055e3abc2f38053183610f4aa3808b10d6382c0378499219e357a180c05727ae034415785e30312321c1ab8e0b2b2e0c021abc0d100ae4f5c1578c870206306c02f83571c461ebc1ffc49905c50d5e068805727ae0abc757860d060307346da42498492015a156c7450e82385a124c4812041040e068805727ae0abc7098103204104d66228c4b0f1e3122081c43d0876325c0f08e7881a3015c2f1851d0a5604d402b82e300ae4f5c1a183510491030e0218de880ef015c081807701a2030c1569021008610cc72c84651d350ab630884770d19030e061810301a2015c7578609055a0d5c021830086af373c0e58e1a81870d5c03b80570bc61474295932d01850d5e1718056860337740e58db0855b071c0ee8db484331a4c9d5935b0d69040e03b80570bc614742958103265a04d662f84bd05c5040e03b8057020610fc0688e8b008637c410c8e550bc60f2c3b487671c2e070c6e5934d08ca3a3a081d02100ad01de067807700ae178c0c48103026a323caf995972bea326a09ac10300ee015c09a95fd1bca076c7054135855a040e03b80d100ae178c0c480431cb2386caf99597183a3a2a03bc0d100ae3abc03b8043193e033c70d8fcd03923a2c3018dce819f015c06782e280ef11dc3b4805707961d9c2f18077269a3abc301868c80ef015c7578077020637c42fe84651bf1040e02b8eaf00ee040c1f48477026a17f40fbc449204104d60e284651ba5040e64d85fd026901de308805727ae01dcafa40d18c6e034408181f68433015c21995468207015c31b80d108ee3abc2fe868a81a3034402b8eaf2042040c21f95f30bfa323c09ac4651945040e02b8b8f04e204d423b82e320423abc1a58351019e1124081860d1ce633aa10ac4eb0e31040e02b82e3019e575c081413580ae0b8c81080d10bc60624acb843318fe033cafb8c9a81a318dc23b80571d5e178c0c4808301a24084aeb861905c6112406795970207115466e8cbb0396330a068c47700ae3abc06895f30c0e1a22068c0571d5e07dc2fe860301a211946f281c51b7d03466fc81c51ba5033e02b85e300a6147429594d08187317c25e407781060d541ab834b1d12077ca0b405780ee030caf980cf01061ea402b40c381a201dcaf980570186033c5ff805708a20346067808300ee57cc02b8477089601dcaf980cf01a2086474581cd2736373a068c0d100ee57cc06781891be237d40e685dd2b2e36c2068c0772be60f3406787670312077c0e28e8b1b961ecc307944080ef033c03b80d11caa040c72c82190ddd040e03b81351c51034603b8e2901a2015a067c05700ee033caf98e2901a3040c03b95f301a1040e2288e58819f01dc0678c8f0206085466541038206011402b8477042e4f8448a421580ae01dc2298e288207015c08181f788ee1a3a081c07701a338a402b810308a6332a067c18903ee13040678c9f0bba0864acb95f4819f015c23b8073019e14bc74d860701a237d40e38dcf03ba386c2be8cf107fd034606782150a5e164467081890ece1da41e68e9b0c0e16ec2f08e9f0602011402b8c1b042e0674058828d01ea13cc0684591819e085422980568a5f0f343b487670312177410c95970b76181c6fc81c71ba508561e687690ece062471d8e3f0bba181c2dd40cf8312033c71d85dd0432565c6f081c71b71033e2f480571836170c1808615113a4b94229852f105e08543969061019d14be29785250a3a14ac4554215983617a402b85c30602185444e92e5042a04c40684301879a1d9c0c487210602164439d872f1d3e3ab43d9860b288116461e687690a5e0d5c292851d031239f474285dd0e4a1a72260c1f700ae3a2c71b810308a633720fbc05703ee130406181351c7e16446dc8137039638122c8c1890ece1da41e686070b761784af68e331c8616fc0398c1b27b6303c162859109ca05a46b18e470bd61a4c267889e8b2337840ee8e048afb149429584e51cd5130602b8451191507de02b84c1026a11a4681936b03ed130632a863708ee1a220fbc455198d04d622880568187114471b405780ee030c09a805703ee172c72a41f7abe6323c2208677108a396a02bc1350186015c03b8c1b0ed21d9c28e87630a5606240fb8e291caa0f142e485d70afa40244408d3b0982397410a84a51062164453885ba8b23179c2fe85ff0c06396c72f8dbf0c4e1a4c0c187a68afb01dc705868303b63792286ce0b0c0607246df41f7826a57cc71b81f71c2e07246e58e792be60624acb85e11d2601fc3078e1718362f4424f873f106e) (ReplayFast.packedGroup 6 0x451489881c51e051ece26a911487a30f2c1e8855109751ebe1ce82f68f5318843474625929a02944cb41038c4a040c48947a7826e4c42081c1030d3b0f3c497410382e21e9c081869d065604d447889270c421d6437086ff2872242a3d3c78f1285040e06789190c4a244c1e7892f0f1e0f2c1e68621088611dcad9810302ee23aa081c32b0f4e4c0c0b88103110e4aac478917311f9040e081853b0b0a240c4a186cd026a53223d3c37306e2263c3abc64118e91c9e3668ca88c4b0f3c3ce892e8207155c2ae855f0ab2040a2e0c3a91cad14363cf879d15410f3e0bc83cf02fa244a1e7c69d0c4a188449b869d09020f3c321879b12790f3e34e84810c4a18842e0854d286e0f3c286858b0aae15b439389570f2a254a393c13d0e4e1d7c3ca8a7f134e29ac2438c410e5b1f9c4634727954e26bc4c283170e4b09b41c689e88b831704553879b155d17063c887951541143634e83cd079612042e08444879f15343b183cf07a21432377c01d002a26222e0c1310b811b7e13792de8c4b189434e46b58ada13a234ec0cf1231190e2a693628a1b050c2864625879a0f2c24084428bd7022c77f40c3818647d22f3c56d09d5172e8fc913904063f122e0c3cb07a24cfa2cad1f7083e47922c8c54d0a5f15b42c5450d8ae214ca094c01d004604a2067c0cf0806007400a808a86af10248f442ad83fa3fea067c3cd0796033c15683010d0614341ab81d10a5d0d5e06783cb079a0ab418085a50b5a1a0c2868357298e401c00e801527de164420581c5237116461e581c5236114be1ab82ad079a0f2cae391688a1b0d5c15683cd079613ce8f4840b23e90d5e1568421082a0f2c1e68301298e033c803801d002a1a0c8f281c503a246bc9f8915a860355fc20a842b084248fa156c4030b5a169415683570c460c02260c5730a650d5e15684030b5a169431184f2855b0d5c3b580cf0b4a009c00a83cb07fe0ab479b84f30cfa1a0c33b944b11323d7478f8f5f034603fc2e486271dfa3b840ff8643114a1edcae981cf05363cb43a78f60855b0d5c1e683cb019e169400a83010cfa1a0c156889903461d3c77b8f290982101c0e78f188983073c78d4301879a0f2c26082af880e104c79c42ad855a0d5c1ff8301019e16b42d283cd003a00541e583d10cfa22643b981a30a2e3bdc27482af0e9a0ad479481bd1e110ffe36283fe86af033c15683cd06ae1434547852f153604d453c95cf14f20f341e585910cee0fac260459194f20f34013801d079602d49bb8977141e048c0838ee7080e3b92297c2ad06ae14345478a950796033c2c8852f080e104c79c867d0cee3cec79e876d0efe3cfc3a48f408b230ab41ab850d151e2a5406784f30cfa19dcadd8f5f0e921dfc7b1452f879a0f2c799841f1e8e19f433b8f491e961db43bf8f4d0e923d3a286c2ad06ae2a541e6879b0f1a28cc54d850d14f213fcae7450d879a0f2c06782ad07a244a42b98a0f09d213ac99b866b0cee06e44e384f303523c221abc3cd0796100c2d685a5003a0d5c31184f309f6141c53f8aa10f3a1e3c51c8aa7225215cc15a8a15266e3c2433581a913990d5e1e6893d0f1e14bc286835715111436297850d079a1e3c06780230b223d14279867d0cee56ec7af874909de1ac42358ed48b2316b41e6801d07960cacad08f29056a287c7848307035227f40db89d88a5f14341d181350a5e13ec493457d856a3bfa297c0cf09e619f433b95bb0e921e12286c3cd0f1e1e745228135145a0d5e27d95ce819f033c1ab44f3879a0f2cac043ff87960f44a84430194be29e427b8a64826b15cc09a42ad87960f348038301019e0ffc203841519120ab2260cf33085f107c7a343ff8602033c1e583cd200e0ffc64682ac87ff0c0406783cb079a401ca6382ac86030f2c1e6900706020d5c156c3cf07a20ab21abc3cd07960d5c79b8f45080a3d421abc3cd07960d5c208841d24790d5e1e683cb2492102c9314301879a0f2ca638c94855f0f341e895a4855b16242c38532819f033c1e683cb055a3ccc2068f34855b10642038f42819f1084067422f86363a6210cc185030e1eb20fbc271204506de1b895e2826b0f341e8822e82070f341e88973045e2612068d03d2b39033e1e683cb084e105491d40c3a40e13548724077897650d425e406f8a9a52ba02bc60b111d010e02b83ff00de01dc0678e0f1cc2015c7578c1b00863994af985ff0c06030a021c06f00ee033c7078e6100ae3abc60d80431cda181c30486050187392c7c78b811ce9010e03b806f019e383c02181dd1bd1010e03b806f0186418469f80d100ae4f5c1468c1b2bae010c6678e69006a31a444e88a10f9e1f1c075800501aa02146b4812b1925030e0378077019e383c0688e6100ae3abc9eb828d183639c42e081031cda04d463481dd018639a209ac07700de306c02b8eaf27ae0a3473080d11ce217041a180cf06a20af430885e7113a4d6435a86931cea182c72590cf1ad2049c0fb41038c0e18243028e4b1f1e086473a40d180ee01bc73080571d5e4f5c0818e0f055e39c439d872701a1040e399874701a339d42ff8e6480df015c810805701a201bc08193d7055e10ec156406f80ae04d4217806f06ae0c04081805727ae03448308eaf183606dc17142498e0213a20dbc28d093207840e58c73191e31fc0db860d1955)))) (q (q (ReplayFast.packedGroup 6 0x4b9c19f863495130cec1a392e714ff146c31a4a79926e4c72538c70d142929ae18294f894cb2d6c5af86e5164d297e1578f3294af16ec4d785fd088502b600b800d0159294e27c92388e4f1c9c8108e1c949b0a0418d82bc94931d742a0881c948b423483184cd211528fe8b9826919f128e62e992ea946727343c34a2d8e1a1c1c2dd4207840e5392511c4f5090e16148bb84aa943f0f5422d4a158ae61e0a040c54d0ada162ca5286c52b6a5054a138051010122ae455814a941f0df43bb49fd8ade15343c389cd25f927cea8c9172916f150c07388b693c717fc34f85ba93b30b3c165919e93a743a416690d0810f0224043802880931ddc28b851f0f0e4b2434840158126012400a49cd8c0a4b9c31488b8938f1bfc4cd49c180f20fea4d7c6290c0e16ea4d3c6210ea1265e2c794a5067a0cec99387850cce23da4c7c4870ab213624c4c56d043509262b6848d049126162af91510b0925fe0268cf507ce177c3bd40db8c56025c2274015802a036a4bbc0152acd03c600a80f092e700546804959802a53724abc015285d046e00a811a929b0054a7641af802a06ba4a1c0151a4d0cbe00a832e926f005466f492f802a510a41dc01510751a4600a8690924f0054a204919802a31e2489c0151941240e00a949891ef0054a4746c1802a1b02478c01526a923ae00a933a8ef300543bc48b9802a4cba2ddc0150b7500a600a80288fd34c142d4844e8fb715cc37e87828a4b011c1f042158a4a1d9429592ef04291a763b3851d0ec614ac36b86d90bbe12ea2dbcbc9014a2de22d9c6031c89074e02f841520d1071e02181d3038e360a2d6d4e9104d16960e981bb1b9516360218c7b03fe327a2c0c1bb03a231fa248c0431b62361c0df8c82879f17fc38a41f38b3e1c520d0c157097612f4026943482071d8ca9083588197032c0818ff708a23f92081c45508b24922065d2871ff6114c9294015879e24bc0658014819f0c6c8394015879e24bc4758015019e2914065869c819f00543be83cf122624ba013c56f0f05008e1d492fc803b0e8c3f44015803a09d41b98023004e05dc32780150b1a0c9424880ce802b009c00e864f02ee09d41b985a5002a37cc0d19364804f007413a817d125e23dc01381710656032c0818903155e1b843c789d3266625fa067d01f0785009e00e8373298607cc2d6839f1aa1007600e817d125e24dc0658926803b23c41bb832b02e24c0c06789190c4216b42d985b70b4a411400e8027002a008c3ed81a10b0222e497c45818b5a16cc2db85a5208a0074013801500461f6c0d088b9203606f40eb9036854b160415281cf03a606ec8d442a5854a06f49624903819e321448148f7819623da49ec3a30f0923f609784ee91e3040c49e483586aa20d245cc8fd018223c20f9c1f30d391bbe0e881bb03a63c421e6d123226a071477a42a5a31e07048ee41f3854a250c45c80cb0f2e07cc4a642a592860a943c7893c854b255c13986ef08f6250c45c85a5002a008c3b1817706ee02b498182a506560c943c981a5079a0022152c273073e169400a837303ce4c0c11282a50345250e065894291030dc444048b9819622e44894957819616cc2d6866e929b25345228793147125363cb879f154d244e48988eb8f2e250a45cc0cb0b6616b433788b90ce6518c2a883772b6e4c0c19583252a4522e633980cb0b6616b4337893d01961e3c2d28015004622e41b9837506e202cc0d089af12ae27f432080a503263eaa45cc0cb11d622e4485c32b2605240e529878f14ad23de45c88eb8f261e6455748b9954e1e3c55048a5a7021e1a445c55f0b0920d602182268fd30ddc1e1462586e225621ffc4f5036b56e4a264135820e2542094c3231069032e3f481b5026a04a41d9857b003a008c4b780cb02da373445280cf0206294c1ff86248fd304a40da83b30af605fc0818973117224f2312c94d06c2567c29c8a4d1492156423d858511121f7c0a6944d0c4a37cc4f1471b8b0a1436427888a87a30fac23641b5836a1434a25864f0706155400a8023015e055c07a83d08a1b1434094458d87022324327950b2a4506d609483b30af605fc94781b5022a044c38d4577875e09821e6c9f30326269a1e5c7bb11161612145c7e922e507ce1e683cb019e163451141b5803a008c2bb83af12de5302094c47b122625dc49e81770046005405688eb06ee0e8c3b285ad003a54840da88f703e60ad4a3b866b025209720f9c3a306ee4af4a908177004600540568765064a16cc2d28027002a16dc01181a305160d640f9864f045123de1bb94d8836b16cc2d685a5079a007400a802304ea09cc0d088f7019623f40da81f3014a0d644c281a912160a04481819300123e8c7b8867b08d63eb24c2cfb51ee63edc235867b1f7d25de0818799126d25ce06788a512311fa63f4858492b30c9c1e14953a2e6030423d941e924f1e4c4a1491f80864fba48ac5430d5a4ae2464c3810c9e1dd245ec381284122ee0c9826d22690f4652d952301ee0f4245cc015004615541c1944b0c9e02bc2bc48b7a89a22aea1684aa914b18849e148319062563c79748a383ca09160608244913f154444ec64f28c5226e1d18260911b0e0c0ab488186324f9a422c37d057920d614083a9265520c6ac88417084648323e8c27b06121b9ca8647c78dca0c3c0d491ac8f6f) (q (ReplayFast.packedGroup 6 0x62415c837507290e861d083b913a6437a1dcc2d113b2463a1d0d1e313b243a21cac18b03120e544e481a92242467c8c782cf03aa43440938f04872b1b9418791e286eb00b42dc83a3073a16bc38b81c7073e062c1ba82670f8e268a1bac18b03122724372830f235a06ec8ac41c781ca00b41ce8991073a0e8c50d828d0676071c3908327174e285c3c7817d1415071e1ce839f136a099c1ba839d0b720e8c2d78717143606248a38a1103121e340e387290efe285c542913f0ce2450a1bac39d142216e41d185af0e2e0e7c4da826703160dd48cf872b232d0dd61ce839f136a099c19d818f031206fc0de83b9057204c478b40e5805a0e7c1ce85a70b72062407283950ed60dd436b83a11322276c4da8267032645121d0c02d073e0e8c1d089f9092226aa1d0c5a70b720e543b583750dae00b41d1839d0b5e1c5c072839f03120e844c389b11392064c372918c8743169c2dc876b0dae062c0d4919d23a6099c37289a286eb0e5401683a302ba0dd42c0802d073e0e8c1d0849113f10e861ca815d005a0e7c1d0858102ba0e541de8bc88b0305741ca802d073a0e8c50d878f14150e863c789c2872b00b41d088ed005a0e7c1ce83a3072a27e44d58a1b092327541dec18b0312099c0d4819322410e561ca817d12661e4c4954395877a00b41ce817711fe241c0168387127223cca7b839512350ef6016839f11f1071e5088793141503960728939005a0e8c49f878f038e057449540e58d4a071c52d8013004200b4059802529ee03fc1cf839d07460e841c388f301ca27e450d898113aa2554539836504f604fc0f29405014a039c3ee8cb30cc10396012801301fe23fc3af836501ca25ac4b1895d128a501413d81e5256503961b2875f027e03944a789bd140607943da40e5827e0d943af818901ca26d44a481e5280a029407387dd28163dfa072c13f06ca1d7c0c4827b072a251ca2680e7014a1f747bf80e51f010e5613d813f06ca1d7c0f286610fba513447341c7838e00b449986a500de0e8c19d83950eee15443c989f90d5a29ca1cac6a513da1ab4a588a60838f00b45bc956507420e8c1ce839f070e0ef40e389e50d4a16d42d785a70b7225dca0a8491155627d44bd8a17139e2a041b2813f0ad6079432f8394892316e42d787170c82018c2c08aa314221ba453d43bd93ca152c1de41c7838e12041decc59077a12420e3c5b90b5e1c5c0e3864100c616045518a110dd229ec3c7852f18b1160635589f90dca276a0e3caab153a27d44bd8a17139e1d7c1b2813f0ad609ec37281e5104223843e68780805b05f40e3802d0eca16041de8a8b0f1a2a5a2c0c02d038e05f43b1876515562a743c98a9089232aac3c98a9c877b1e643c78aa2838f0ef401687630eca05740e389a906eb26ac3c7899e838f00b42d2818b0312071c31b8137092216042c681c51b05071e01683bd0b4a071c3a683750ec61d940c48a6d155627d43bf87ae94db00b41de815d0b4a071c3a683750eca24fc0c4878f0efe27b43d7c1931b4619c46d345a5805a0d0c1e143bd805a0d0c5b44375831606247008dad037637620e3c18b0312071c6f88d87038236c20e3c18b0312071c2d28d9e805b004c0c6801b031e00840168377170231741ac402d86ea063400d818f077a00b21bacc5706ea29b44d48c7b0f5e268a536c18b03120a923d7c79902fa267a1bacc5714da1ebc0c58189054a0dd41b894bf18be31ee3108c6f8026006c045402d86b20504a5f802c98bf169c2dc81890dae317c63d8c7f03fe31bc7cf4c7f8c6e0624637936098f706241018201226a31be3b687391539317e62f82030402451262fcfaf03fe3f4262bc7af14da0ef447983750026008462f80ab18ad317e0c581890406080463d4c578316062462b81ff079a070c7cd4c57831606247d88eb7037e3e72536c18d031e317c1ac49e593ca2a744fa86ad14d9279663789e50d5227ba3d7c0310f5e4b223dbc7b718ae46740df8f248f5f0dc40c58189077a0a9447f8c7f0026006c0c488f30256022c0c987af02fa1104004890712560c1c2c1914e98ff0dc41de88ff0312062c152818d2b8219c412d88f311f2064c1338c7b9de60f3463cc1c9224131de1e68c739e2e06fc8c74c6f8d561abc5334c6b9f3a3ec40de8fc098bf004c00d802102823176055802c98b32a2c4f686ab1521315e0e881bb1e29313e1b98013031a062401082751d211c962b6854b091a4abc3a584ec82bb05f4392893902ba243c3c8893f155e09ac47c415d82ba243a626c6e92a1905763ae88ff02f205cc47388ed0f2224fc2b789c728ee241c47c827b060a057496b8101020e246c5eb8922989705e44aa4c49890234523d7c18b031e1eba621c23f15c530f63c8893e987709ec96b4c398a96162a392c1790e49308e09f85692239306e0098021286e02ba605c4810b151c960b988ed1816306c4738725286e23ca60ed56f11e5306e0be890e82a7054c67991689823529433e94a8981723fc0be8311121d2ffe4838305121d2fd61ea8a2097cb046498c4be38d8a4aba5ebc57329b52f263c789ec974f063c0c48a1128aa276a5c0c1410ec60e0c9644b799346262c35589a8955f15bca3b4aa786760bda550ca9b14761e6451a4a9b8f3a1e7c54e4a958df61bd447b94a4951f0c14a874a898c8a2a2497e85170a46) (ReplayFast.packedGroup 6 0xa6c39b83b9877205744f7491b8156062c2dc874905fa0e844ff8a170b261e7450545b98b5e169c2dc891a927302ac0c5919d037a4782476c0ab0b5e169c0c585b9031204dc47687b70e9e246e1ba83ab17ca1b52476c5af0b4e0a6c251873711da245e1ba83ab17ca299a476c8ed0652164c1dc48ed8652277a1dcc3b913bd239e0bb8c4e911b24cc49c86a912351ed63ce89ce89230ea424846b7a9021adc8e581bf1ec91ade0ec81c11e2517ae1be86da8b6b0c2c6e4879d142d0eae1d587b51475164e4a482c68af30ca471244918dfe16d21d7c35d139108b6188956e831b02946c88c408207264c052894a81570ebc0c6822d020609cc05583bf0f220d240a48c4a875f040c139890e831b0634081422d820608b40c6c18d031619ac1d68263003600844b780c8845b040c055827314760ebc24883be820702ac0818579045a24e22bcc0ab058e040e0818275121d12460bc8916877f0ebc9ce43ab8f6a28d43c68a40872b152c60542c782f20d22081c0ab127223cc47c875d06da040c487879d0f361e444958933127e0eac4e388ed120e04fc06082c722e5040e47c88f303ca02ac49c826507760efc081893f13da0e5429388ed111a4bf2081c78f02050eae0b78348845b1e74495410382fa24aa055c7630316062411680ab020615341d592c91412164c97343ab81560eac4878103129224cc18b854d045a062c0c48387286e306c97388f30cfe55bc77f857911cd0eae3b18976820702ac0c6818f020602ac3b18d3d25920eac24840ab845a004c0c48021077e0e041be8383121e23cc05588ff11ce0c440c980a51f3d0eae1d5898104ed08b61168179045a0f040b68490845b17ac1e0890f126608b413b879f0f2a24ac557893e845b1adc11645eb8782243c47383030646241c35b8389045a3072248c49102fe04cc2aa838302ae004c0108deb015d12460c58013003606240bf84912896275433f85ea93ab062c0098189004237ac3108eff015e04c40724491921e24ac3cf893286eb2a841ba8a2e875f0ebc2488a40879b062c0c483cd13aa31ca649cb8f009e12fa647c79716c932369ed9594991750cca348782990f1a34314868e923f01c402285e1123d320e17882ed06b11e9606a80610f490a1e143946498ff1be414482fa98f7162c09992c098bf154436294a50c9619143bb8751067a185c8bc85ba98bb1874a2b4c598a8a145262bc271258d30f61c1958897ff174c2e8877297cb15bc2a58c0b0c452f8e55185d50c4610ec2974bd981aa0b3c0864bc98d9a4c443934a95a6ee0c8c37f86630cce255c3aa4997952a1b144cb4a8186ba2a020d7c31d035d29ce1ca8a7294db0e4453649d584ca27524c7c4f5131d1b961c986e4922b039c48a42af882a0aba5d3c04325f52e0602193f08a5f152c29749e3831e278a5bcc32317c92da62a88be295570dcc8b74aa38a96505254ec5d32bbd250e1a389429537010c8054a978bae527a41ac34310692a4621b92b49517010c6c34a8187124afa53dc37b231506be1d281ae94e7050c6a64a6d84d6360246ec13f11b92986aa78ca494a70d74a2d423d872208f2519c3032a89286e194950494230c8ca69494386aa250a501c573145a1e1a4fac57306ee0e8c4fa49f985121a8a4faca33266d16d60c7818b0b69043e143810f26dd26d61c089b493db06340c7876507460d624edc76329bd27661d6835893ab062c0c481bb879a06ec0e88f0693a713d44a849c9871a538c65b49bd8d4a29aa4dac64f2b05096e0c5818d04b526c6310808a93530c144f4422d831a06241c0864f045926061c0818d0312193c116944b0d6d25ee09984ba82070eec081497787765484964496b97fe277c18589da92c7062c0c48c6a92bb125c9fd4955aa3e0a924a7c6730d0209724a4d44502b9251e78581c11e8d25161918db692470d842a3814a922f0d24548425b875a096a46ac18f03120de415c45b586460be21dcc3b913d91636a30858a869316d40b9818b069205741948be5031216bc00d818f0d6e23542c686fd04c21d6419d862105724c143e3c12509dd1636473858d127e1e4450b830b0f8d23560c5818d031e06241bc82b9045a0894098867f1dfd1f36116868104490d261a485b592721e6c49943498f9a239c48b8349067615bc0ae89390a921d941b085b50b5e169c009801b031e062401092f1089e251c1948e1d2b160ae41f386a501c204c476784450fce23543b78637128a248a4a3c15d004a16e40c485891c3a39ea48bc7cd155e009400d856f076605743b285b50b72062401092fd0d6e113c70e8497122e162433d9548922f169c00983e702ba16bc2dc818f0b16147c4b9956504ee1a3c3108917124525162d3801307ce1adc48bc91b019613dc48b48e1890e22da446c6550489208633786848f9b30f449c47c7aade26a23dac7b515561e6c55147b58f2a1e4454e47af84d20eda1cac14307291b960838a528b4b1f74620458d871a0e244b1458184d227a212dc66b04b512463c78a3a87731e744fa43af8f3a1e5c55543958eca0ebc964437595362a2c3cd8a90838f0edc3cf8bd881cb1554446402d81ca00b41cf958681cb00b407283750676063c0c4832705760ae409281c703160e843a482a486eb00b41d1893f01ca0c942dc802d07460e742d78717038e03941cf833b031e))) (q (ReplayFast.packedGroup 6 0x26e46f1885a9363512c52d864502ba26be3338a70933f1e7c515499187fa2492430c8610f3a1e640bb8a3690c3151454681770f3628c2106c8e907fa15144308991133e26ac1068a77113628c2106c9250a761d741e483c70ae61bf444d94770fb64a3c4dc865512ce156c060813f041a11d24d5ca83113628f24cfc99f1506268e37e85730a8a2a4c1e394770fb64a3c4e889190caa25f42ad80c108ea4ac40b1499f8a8a1e74496471b8ab61c6a4cbc3c71327156c236499187fa23a44308aad0a8a2a640bb879d148521862a283c50792512ca438a5b04b618dc4bb86a51322129c430884f08b611ec53b898b1531264652e8a751317199c3ed498788f624fa4c0c6550e3711ec1e543fd91d21514496855913020f1429c847b07fa1c6c07243fd8a720f141e480e101ee0ff448e4981927605dc4af894a92ff0cac64249778a8a14e429f8a62920f0f141e48537120d25ae352955887970f1c1e5846c92d31e743cb8aac92c724ec3c78940853b0a740c989ac92bf1e744884959870615544bf80e500a217341f385db1879211618e88448e37027438d845c92af151423d8974929b2194370952c9297151449642d983520b6248bc3c9078e245a4a4d2b108d924fe1cb88fa92733b3c2a493b4926f15b49cc49338d720b9a497c3f907f6167c00683e292570f8c551491387f250744894903920625a2493c54b0b16148436294a52b864fd425e491b8c160b0a48cc38b071a257a48bc7d71d45244e3338026921f16842274907a75212a2481c9bb11f7030448148f98a9a162a47ac6ad116d15162a2817311dd216642784628af3216c25345458a8a0f1c47c864308ee15a442c88fb075a51c42bc865507060e0423688e911ea554c42a4903878e15a4980816291f325042a2856b0ebe04fc1e488f90a8e207c3ee943711ff310447a48f982f223a247bc13f079214543f9816091e715ac3c04545927623cc2a28aaf11f523ce49d88f30f222502479c17d122121b638884ee89b30f241e3810709b221b43f98cb691db0ea42bc487da81e21f22a2c13f11da15a41e4875d0a8a207242cc56901820f1c23b846f10b21fcc8b948ed8fd645ca475c371269d239e2ad93211049084663182110f3a1e7c3cb8c668423318c4738c330f2630da057c211015d239e3c787991869235659b8799167122e659a8b5d111f1e6c5ad484585022112446c1e704e2508a3ebc3c910391f1e5fd8c0118a21abc63047b7899e132c87647b583da026a3bcc04f17791bce87690f3099643ba009c01318bd1b0600989968d23004c4fa45f98026280a2ddc0131529005600980148b73004c53c40878026021a2dac013135d16be0098a2c8b4f004c52b4593802627322bcc01313f9015e00980568923004c9d240f1802603c21e6c01312b10efe00989568237004c08d43bd802625320d7c013035d0cbe009832e8773004c49b43ab802624ba1bac0130d210d26009892685cf004c48c42c78026244a12dc0131205063e00988f68317004c36041898026223a0aec01311d504be00987788167004c45c40ab802616ea014c013005100b6379877680430cf43b886a28027008405589b5005a004c487401b8cbe228a009c12f00261e544994013825e24cc05980210f3e24fc49580130036190c240808a825f006c00980b30156062c0c4812f13620a92097c137016702ac01089b5005a062c0c78189016647440ae812f1326267c3cb879f1356268c12d84910af2261c4c8896b131606a41e691210e9e1edc14d813320f5057605589b5005a16bc2d389490c4624cc48784810f2a190c49f412f815600844da802d031e243c49587970f3e24fc499825b092215e447c8907077a23fa059c021015626d4055802d121e09b4479402181660082081c2e7038a074480b40b38156239c01640258386073c778402180420b1c48740218042243c13580250f6a270a012c0ab04b60efa010c025004202ac2d3818b00260624152810301660efc31083e318de03440ae859301f62fd451240b3820602cc010801b0b5e02ac0c58189054a188498286fd0f8d040e055818b03120a9405980210b5e0dd42dc8be3026222343db40b3804a16bc00d92f1004202ac0c58189054a02cc081812f07560efc24886210b6a0d221d5c6210b260d2651083eb145104be055818b03120a942d785a70026006c1ba83ab0c462f9424083e70262522a081c021015604c41e640b38156062c0c49139232606f48eb402582660086055818b003600940c483b90bf200841df849101660cec1308123251e040c097874d23a1040e055818b03120a943a482bf12d644d4843894b23b502ce24880ab016625ac096812b079902ce0c7818906520ae2010c5f902ba0ca42fc815d031e062415c88d506f60d240558013004202cc08189628bf30ee405585af0b4e062c0c48375075604b415285f90b722f944f28939228917e6055818b03120a942dc82be87730ee40c4818b015625521dcc0ab031606241dc913d232e06fc0de8f1f026e476a1dcc0ab031606241dc906b20f606fc0de8edd026e421a1dcc0ab031223b486083b90bf245143a785b88bf303542d785a709461cdc2fc874d122d17e60c480ab031644840339329228e17e434987d687730624055913512361d1415f9145052e0ee2476c8ed1236252e0c482bf1272) (q (ReplayFast.packedGroup 6 0x15dc947896f065e1bec672861d05b61bfc4928711812e04f44a5853d0fae215405a8655251e1b8448b8583132d1bfe1e283c71c4e394c2f18dbd0382364a16dd2f1264a01e416d41c7929615641e483c7038d1b5e484862986461bfc9bb83a90f82199c33186d70c5202aa36bc61d0eb118a663f8d6f29ad16961df87530c3a22a405543378dfe4d1c290829d26f24ddc3338663031e52b4055429d85124b62062c94b0f3a1e5c14e838d071203144b4897d1c822862062c38907160e3419980c507120e2c1c6833712ca25bc4db43379c821bfc3e08918818b025c4a5853d027a0f141e4898313ae28740628a8708c615642a894a5103e22f431b88490c5226b2062d30d018a28447d295a0853b252c3cb809706c21e7429e813d0792169436b871110ce22dc4fd8861289a039c2bf85010fba1f8452a881f101a217c3108337095a28443528a1d11920c1414e48b79d4222643638329031e1c043aa48678b4a1c444a5879d0f2e1b5c431c261075a15dc37e8097129614f4024886310c251342c185010fc2240c42f862129de12b2431c94b12c226cc23d88fa8e23252c3ce89a312d116964a5879d012e14f443185a512d229bc54184f510c215644fb83290e22286426c897d016a0cbc32a86cb079611f49888a508e23025c4a5853d26ee357432a8a5108fa0f2a2d2c86312961e5c04b853d08c61694388858311d2219c52e899d289a23243f086a510be12b2433c711129613ec27a8a47133218843279373198a0cbc4df88fb12e11c46024894b0e2215644338861131a22f49b98517065e4d1c4b084d913b9219e4a58559133222f49b98517065e4d1c4b684d914091c4652e886113d5169602488b711d216944f58049129615643888867251e1f044b089b309b2079413489dd1bf60912433c097129614f41e283c9078e1b8437a86fb2a5a063c433896b0ee51c464a58559012e0f241e38517268e277462084d90fba1c444b040498ec6383444c837d0d8e146428b864b0c8a01241ba83450d461e0c333818e8b4b23a404b85a514b923a64a588e914ba279c27d83290d8e4c4452348e9929613d428089eb14960ca49f948b7812e252c29e88b714ba513443087e10a02217c52584ad0d4a4c44181956e916f252c4bb809710c216962d2894b07920f1c95588652a5a1b8494787c112da45cc4df48619296025ca2680e70fc2217c4304463929629d454384f5116e118c4d648b7812e0f244648df30d4a22dc4fd4463812e252c29e83c5014a31043f187e1109e217c23188610c6e039c44c89fa90c7252c3cb879d012e14f41e28863155a1544a5288bd0c6e1dee4d680a50ef63102431c6c112961e7404b8361150616ec50c830b10b227dc13d88630dc22a3c4be896f13a209aca3548639296156494787c112fa274426c8583127d21661948bc88ef721643f14711929a4a3a36bc94b0dae09842bb833b075a268c2c7896d130e26fa36bca75155a5294009864b0c8a1a4638086f7015518a605284628b4f025c09e83c91271151625688630fce513211dc27b061208ea283c66315111376328877a895b025c1e283c901ce12b204bc545012e24b21eec4cf248d08360f581e927f5025e04b88e8838f041c65b933109b9025e10687971282071c4af809707ba141c4c083830aaa05042b9944b0b4e0fcc322818f14b602cc249934309da036c4dc45a7a89615cc322864b14b616bc50a86070b6a4c1434c92608a0f260428389590a8a0f141e384830b0648ea283c57312b2141ca798a5b28961f6c36186290ce6169a283c3c7078a256471385390aaa1a4436b816d133e157c1c688f7020213bc388870d0a0e391409b91af241a0b2c18b8a128a0f15541c18593088e141c54485ae9373049407249a18bb21b6a4cfc9a112d91b5e51b8503144d141e2e985d118790f765568a6f0a0613d41ee8a9e812f257c04b948712750f7654189a31355025e0e3895f012e0f740e3895f0f26025a1eec1770f2e28da04bc097126a05dc27e899e81e32a0c27e8a9e812f141c62d83dd02ee03c408b81110052025c552879f1485025e24680f702ee154c0a087650ae614cc04b80e5153e1e7c51e450798b6366c2ef80f71372141c36b8a9e9373316c6cd85df01ee294436bd33501c903c64a08c5b1b36177c0a087650ae612bc9cc94270e0e16bc1fa844d01e226c436b495f82ee257a4dad1731371268628189789323264453e850314b9264627e84f514d12606492897789ea24724b8c97109ea25b24baca2b09ea289a43ec553255d21861e283c90a6e12a20e3c8e9038e08360bb8910838f08343cb81c6841b071c10688e887fb096c3808ea4841b15140bb8a31041a21842a2817714620e0c1fe48618a8a05dc518816d12ea15ac09f875f078a0f2453187911526296c352897710f90ff62a287950b1e2a32106c7911525071e47483fd0a8a08344308981152629dc54c8545151a15142aa8691146215cc1e283c91bd626c4a3b89771342296c8948a63138a0d7c3528a0d04d2129c18688630f7e071a4c0c8e9041a21844c889b5153e2a942b989bb14d214dc73189790abe512c322864b0b5e26043c149bb936223a24dac99111d2083443089b5128226c449d49b5928223a41068861127626442b9879f11d20f141e4855514b61a4473186a5144e259ca3b8537094e) (ReplayFast.packedGroup 6 0x2ccc1e48b5706ee1e4c5aa875f06d6029462087dd0fc64aac40193d927960cac10293031605081604b832b00c224840f280b90cc209e406b820b162a09ec592810d29f61f5413287ab032a0812105c37711321b1c31b82bb0322082a2a2cb530f2e05dc59944d98aba11ec256d1730182197ca0f43c996a61e3c3ce879916b22ccc5aa84ad07922bba256cb530f3a2ccc0b88b530f1e2d643ce8b330f322d5456c84d916060e5c25644d9874619ac13987c126ee517c37d84b3867e34a2256cad922e603040f282670fde0914403865504824ddc0d48b2488db378c412445b8c9e2274a258551158251345a4419d833a4ff464943cd86ee517a1e5c27529850f2613a8373078f0cac95e42db8c160b6a1e2c49301550f062b9833b06824bf4a4b85f8838f15cc24685510ec61dcc97386cf06760d042fc862f25f903c63aa87590d161ae4062c617031d025e04b894b0a7a0f2406283c1038e2a942ae813d0ebe207c42d859b0fce116c07883c51882269444e88c90aa21a9453484d9094d0f064a5879307821954078845b012e14f40e3857f28c615442bc871a838f071c0b8845a838f0f1c22d83a312960f0432a80f1038e031404b853d0cce198c1e685f912ae26443be43c788b60e8c1e081c7078e198c2fc43c79296157c1e0865501e2116c06280970a7a199c33183cd08f626441e543c181e2116c062894b012e11b499b8517113a518c31b83c118ea26921e0c45b08da24f425680f106ee4cdc28b80b30c1617fca318637113a1b842ab81c7074617e404b894b0a7a04f41e3854509fa245c2598e5308ee1d0c34683c11c1115164a5809718ea2672259c94b09fa12ca236c45b01e2025c4a5853d078a0f242a287930afe56dca3186a50aa215e453a846d094e09d40b8885d0d16260c4448477111515160628097129614f409e83c9154a1d7c2ae859b103e1f9c42d845b01e203142568097129614f41e283c91882269444e88c9219615443528a690a8a129c2808619149d15fe04b894b0a7a0f1431b864f0ef512b62d485b101e2116c4a5818f151256dca3186a50a36154431a81eb0afe11b42ae84ac8aff031426c457992961e4c2818a7489b3252c48e8503126912b60628097129614f409e83c5079211b43af8793103e15e4534446d812e252c29e83c5079229d44d684a7285a3102078c94b018a03c43cc893481e312b422d846d0cc64cdc2b980c512962a7c078847b0dad11b60e3845b095a0e8c2fc894b0ab6031404b853d027a0f24236858312761d743cc851514fa1fcc388891712f21b848b987c1139511b60e3845b095a0e8c2fc894b0ab6025c29e813d079211b41e585850caa221c49e881f0dc21d742598a82895b03144a584ad153e1e4c55644ad818a252c3cc878f154911b64a5855b038e116c06280970a7a04f41e483c7074617e4078875d0f3221ec28a8a7d0f761fcc388846d12f2195465b85b91425071e22d80c51296167c2d081c70b0612b43c9879909b20f3455680f10ae605c4a3b897d127e27421e6c377079913664a581c7095a140c3c9858308b603144c88a7502e215cca3b899f127e26fa256c94b038e160c2d0859f08b6031404b853d078a12b41bb83cd14d21514adb86370ca213644d24545812e252c29e86a5031615144f844ad9296071c2c1857f0b42167c22d80c5012e14f409e83c9078e2a7c3ae878f0b4e21ec55280e10f7611b432a9337127a148428b8573132212ec0c484bc838f031404b894b0a7a04f41e481c7095a156c36b8a9f0eba4eca36bc94b0ab6025c29e83c9078e1e4c3cc8aad0dae25f449f858513a2221c3e0947710ca1b842b9952d15051b5e4a587990f262ab42ad80970a7a02d432a83ca895b071c2d0859f08b6025c4a5853d06ee192c25683cd28c61a940c585170dae1e4c37f8a75266e19543bec55b07951bfe4a5879308b6025c29e83c507920f1c253885b10a621844fd93370caa264a36bc0c514d221844f844ad8c9656da22dc45b1221118e2a8815d0ee5116e4a580c50f3e24d20e3c47b12950316062894b038e258a062c0c529ee071c22d87e70b361f8442f8463095a22dc4fd44ad94ea025c4a5853d10c212b428086a52b6629522cdc097129614f409e83c90ebe157428a445b818a53dc48e81c7012e513422d89fb1132310432789ac88b7025c4a5853d0792157409e875f103e2124a2683c50b36160c22d8637113224022cdc097129614f41e4855d027a1d7c40f885b078a129c35288c911fe025a062c1c7018a025c4a5853d027a0f24521875f0aba1e3c40f8a3d0fba166c51586ff144e25d436b89170dd2280237fc0970aa222f462089948daf025c4a5853d079204f440f885b0fba0f14483944d094e03844f086a51089166e04b894b0a7a0f2409e881f0fba166c04b894b0a7a1b4c5b489e101c245ea2cdca27289a22dc4f044d9abb2116a259c097129614f41e483c70ff254b20e3c94b0ab61b5c16280c50dfe1f5c0e383330eba0314262889b13561b044318a26838f1c84062877d0dae0b1437f87d70eba1e8c47188a7129624940e3896712fa53dc024897112da21844b041c79296166c26c8cb7038e160c3f7893f0f7612cc4cb47d7812e252c29e813d079214543f987d7113609844b383ad13691f5e04b813d129614f41e485150fe6249465b88ee8dff)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22f428c8deb0dea15040908b0f15fa2cc455d8b3b0732156c32f944d0fba235c3c086e126f90486378937311921ae449f86a50a8237ac3cb8b1d15922d444888a6b0ab611ec3ee8b2d036a214c0908b468de31e942b994770aee1bf44af879d15fa2b4c23d86f092bf11ec58486f115bd255e28385af0156199c50a494d86d20d9c5bf41b58a7a14040da494b9422188444649418856107c79a493f9316141c0554473877e11ca378c0c10de11bfe60383d5180907de2b99476833309c40f3837903ee089c6be8687015a066437f493b8d1a1a2c30b8348927309ac58549359192141c4d7818a925b0e241c58afa923b0f7c2ef8a608f9716bc50a4649891a13a403e939888e71bf43a8862112390e061c78389175d048638283a7261a0484a4d87cb016e522443f849307d20fcc458838108e61924055834d0caa18d248ec48d0ae61bf45eb891d1429249629e853716f92486276891d89d2045c8be486b90d608a248cd08d094a47a248bd3052a4a04e22bacc1f16f651345f84115822a15d49be891b09d51b7636e875092232b2458e80e7124521f69a5887c9213011c987487d90fa2d3226ec69909d10e061c086c309b9241e5fc8b8301ce30fa481d173161124068b98afc83d707ac11548ff8eca079c4ec48fb86fe00a405380f302ad23de096875891df0c441858b0c91db3cac8d281c523b123a681085d51dfd238e3318634914f2ca42818b22911b56849cd8b7891172d8c2818b5090ff1464838487d96c21abc58c487b8c6a02aa433d49505ca21f2431cad315ba21863cd8ade90ab2b5c2818adc8a7714ec29b8b4e90a32ef49eb8446909b066c4b942a780860a9a424c38f073255b2406c49309d91ec69eb932309711a8e24986a2819f04640674651822e1ec2053c0a70ca11fe622785b10b521c5a112c1e704e208923ebc30f28491ec608880288f571eac5b1879916c91eae3c7879316c11e963d2879d191d1e9659d878f16711e8e13a877d873a5442148c0db05211dee37087c08e370ee43e0471186ea199c49e45418702163a071c0e30a811bd61c0864f111a2322375c66b151251dc28b87c10df61bd4375818f29591bfe5c0825c8a1b4dcc1ba445f8a7214041ea85850a1a117a375c3752b511946054802880170354086937f00151926328864901551b5e306871e8d9f0d9c0a6462f865e169e30e83291a81167605693568b370f5422e457984de0c9497a44a7894e15e22ccc6a52b65025e04b87a481c7025c071400b812e002a2bcc09710fd151604b85988a83025c2ce44a7812e1ec2236c0970f550f2e04b86ea879312049b142a386e60f2a122c5410d5e5392105c4430c1633c2102c3d3094d05ee13d942482eb09d4312401d8aaa227200dc01b003a2abc581817515de082c1028b55003a1e6ca1b8b5682eb08145aa801b003a05d4560817b16661e6c1c5835f04d22d5c731838315b223b4592830d054505d61028b5502ea2ccc3cd838b04d22d5c122837d162a0c4c4f44245803a08145aa879b16ae15349738637031905d600d801d267219540f2817515b2099c122423d8df6009a119c7eb0fda1eb440a8232840b08140bc801c840b007400d89c7164a0814599838915820d842368b03047a2c541e4826506160edc41292ab02e645cc56c446d803a2abc00d42a388da0eda11ec01b003a0814599817315b2271c592830504f60a8c5608361027a0e242b7943716ae1d7496b8b490a964d8c23b9173018215a43f587ef0fda1bc43d687bb102a1b8411e847087930814599801d0036271c592856f28ee2c0c1948c8b03520c2c135918e85472bbc560801d00360a8c58a83c9155e2c0a1e4c2051666007400d89c7164a0c141c4858085472b041028b33003a006c2b7944516ae51dc581816f8c82063200dcb5905462d5c00e943716b20a8c5ab820516661e541c78b5500362b0400e9445162a08b4577401b96b20a8c5ab801d15de0814599879516aa511458a838f0ebe05bc52d944b290e096c56c86a50bb218dc3228b490c2e04fc00d8b030cd20f24592830504f615142bc82650aff064c54045798a7e00743468c4908ee287c59f454586be212442688510cc220343df8c71076d0f26334879516aa0b1c1518b57003a1e545aa9445162a2bbc0cf831103260c8c8aa401b84d2006a151c79104172ccc102c17d003b2d4c1e48b57040a2d641058ac105460074599879f16aa1b04024833711922d2458a89bd164900761e48b57054608145ac83a3113a09d44648517003a1e1c97e8605063e4e0222dc27528bd0a8e1058ac1040a2d641e48b5716a62bbc1b582a316661e7c5aa86c100920cdc5a48b15164a51341c483050fbe209c1db82691bb62c0a151cb53041614e456083c916ae0a8c5aa8c4118ea11ec2ad87df0c6e2224a3185850aa254f2151c3c916ae0ddc1028b590b1e2d241058ac106d6012419b8b15164a3104073827b03260c1ca1f420b87922d5c1058deb15dd082e1e48b572896296c2ec820516b2398c56c8b5302ee2ccc1c6879f06be2d546fb83370c8a2c545928375060a1f0451f8b02840b2d4c3cb8b3302e2151456083c916ae2d4c3cb8b330f262d54a7b8b4906ee08145778df304ea193c4648b1529f6517c352836708b6039c59283470fc209ec113880d0545081656c839b0a8a2b0409e8b530f2e) (ReplayFast.packedGroup 6 0x11ba517c0a525a231022d6c38b060a09ec2d687ae945b4b4c6204a2b8a8e5612154c2a9284528a6925928508423d4a513c0c3148a128487084cf23e12896ac6830114bd288e3038a21a736097250fc4f712a123fe0a0837f11fd1c2637e80268b730e4c4a8426f8a0e09bc1f7c59f07dd069638483b9031e06921f7c6670b710fb61f683ef094d28266f98a128a1b141c45e88c926e6143428b8a0892a74ab43d7c35f07161eba304c65512a517069bb85c10c1204a250ecb1b0f322c6250cc3731ca10a2e23d828a942f0ddca3b85171415284e1be86c711320c741408d44941b1fc446f86bc93871f7c46789c29417141c38d864b25cd282635c87830cce02aa502c66b26ee3552388cabf18822bb21d3d44b0aaa52bc2ec871104b507a64648507251e02d4302818a8287232444e85070316145c333933682370a041d3814313b607a41bc8db30235280e5848df7160d28061a6833f057927fe5748c4115752116363884482370c74363819b27c60b1c08d821e93fb2ef411449fba94a004c3258645058d27e63ac82fb05f2185c6b741c78aa252740e349f7a96631d24fac6550cca1e041df94f493e3124c96c49ef95c21e5c56949ed95c21e3c56f49eb95c2279e3c98adc93cb1e5c55d49e195d21e5c57b49df963a1e3c58d49dd965a1e3c59549d99562029456548f18cd223c24ebcac913ab1e3c56349d1988211fcadc49cf958e1e6456249cd95e61e6457a49cba55626ca4e4cc41014a363a401c36d0c821d7462080a50fba1f8c74a86611006501a4e1c36f2b622064070809d057a535411549b588f656e24a9c55f12a5269623f8aea933b11fc0da494d8c9a33f2304c6091add24d61bb86c7113237cc3128327068a35120dcc1b909d123c630c868c91d7531455a48359592029457b47d391e224d22bcc75d18b111c601e87d2844315642bc41a18a520682081c10304410ace23d8470854f0acc15347118b521c4237ac39d11d51b7e1ae894c87030e341c046d19be61bd2365c07b00350a7637c829c8b3b1d2451c45798a6e288a0d0c51b034111ce41a8ce8889b0e2c1c78b0a8787141c1be826f031614643ba864b031e16bc6a441f183e21f6a137c37d03161dda0f8c98b0cc611ca0d2c37d0da21dd2090cea10d9602aa027c44d03e1012e0d2804f0096039203dc12106e601ec13781710af205dc3be839f04de079c2ce9353001a02b436f434f806239349b3407b824205c406689b5078605dc44f848d04ea0dcc2bd877d136e1eac280857307464cdc95e8667134a01ec4ce812d284e270c30f80c1069d270e982864d090602b44cb868e936b04841e18171113e09d41b9889b06560a8ca2f8345143603344da89c313961e3c5848b1b13922caa4e5cb0b163a2cb44e4c3071b4927165a3878f1689270e49f878f13772c240608ade927f2c2c0608ae0914f2ca43cc8b2a8a032c1c3cc8b088787048413a8373114e05c43be83c3064a14043278df3134624fc3c9897d960e136456e493f96162d8c4458b2d061e3242280c8a70f5604841e1832506e609d43be8171019a26d449f878f16122b7c5a78b2b03524ccc06086e1206a32142808b44927f04841e1832506e609d43be89b502e20334453857b16162b8459681a9018240d4816902f0b060774819897d206d0f0e453812106e609d43be893f113a23244df8a0713760f0c096887e937f0dcc13a945f13770d1c60b493f82420dcc13a877d02e2229c0bb89bb0f1e24fa4ddcb1d13760c1c59649bb96ca2cb45a88b1d18762b224d9c9b31615229e0908275113615cc99b9129133a05c44d280cd10da26ec46485e10ba655a44aa834f10aa229c37789bd0a061d0458081a9225926f60608b069377048413a8373257a05c41928177060644a444d893f0f322d345948ac518762c624dcd173160d26de56e879915bd26d64a28e38936745cc57049ad959e5134558459daa3a16742bc86de933b198c4ce49ab8cc602aa4d2c373026e4af24d1c1b32866180c343498d931a13ba238c55b08e1267e41a837319d20f0a4cec3a30bf10156092812b00aa19424ccd2e70eea1544a4646ad8d5a2efa436cea91c72046443644c18eca13024cbc5d1292126561f985ff09dd037e1a680df11e1264e2d192ce93231c4c17e498d89261c5a4c3c60b2969260e0f4809a912f124c44b41b9837213aa4c0d39b27fe0bf2143c5190a2e21fc9ff84ea823b047414348978e1627e203dc573112e432403d497d8c42120a4b2d4a3045523b6476919503b625924bcc9710eb5246648c920492e3110c4b8844892c31d644b0875a92ef00244bb8f2b037e46924bbc1d52b9525d64ba849f094204c48574975a49e04c4251909a92e3011cacd496d801225b40eb81bd238125b691381c1234925ae43a84e88dbf09bc0f3837328561b7a47ec3f30eb223f422349698d1a321c33749678e9a1a3a17ac2f51d7d25960e18f0c92c3178434849358052029c04d41218af60484a53912912be193c4648deb038e1a9449a896112c72cdc55d8b1f166208ec58749618f3e2d345948ac514d62c624afc8d50de31e7c3ce8b60824304846f986f0927f2c6c5848b4f15be2b1c488d2d3289904863788deb0a824dcc46486f50d7224fc090891115fa2b4c26c8b3a92231e5c5858b5115c24b4c48841218de24dcc46486b9127e)) (q (ReplayFast.packedGroup 6 0x1dd644c86c70eb619fc49a47538ea62e1a273c4e70eb1047e07a837b02820a041d2811f14991d4e0bb8c28818b0df436387770a321dd43a98d4901892a661be8a98870f2bb41c38ae909ea226c00d4a9f86e22a661929302819f1c140674a958af6006c468c4fd11a12a4e9ed82b50c061122180d3db06020ad2546d5750c45289615a825c896f1a043ba442fa7b612da180c60d09dd0abeac68a2506020abc2174a89882249ba53ec153035e076494a926f09aa443a0d7cf631dd613547a2411f823e06ba53bd10b09aa498a0a5c36b0a7a052a537d25909aa43da4c6c8192b462bd249ec98d09d5059651b81648e3f168c2cf871e864f0e8c3128d39064e24f433186670cf234c40554a1388ca228a492c01b0d67249435949cb8f262daa492c3d10146249403d89cb13ce05dc5098af50f1e2bda509c9251396279c51689d69407117c5a349d58fba31044ea49e78ae6182499b49cb924a05dc13784d900f62b2457b8c4113961f72492c92513da22dc4f38ae1124b226c13789b68ff711f45a246b380361acc0908a6e837343240dc46b3a55209bc4af44a783ca099ca29438795da140c57941758c3a1d42057c4f514f9028e57c86b306520f443fd8371124a129c6f982a304ea05d403d86cb02ee0d141a3838717821b340578a030f1e2e6c5ee8b77196e041c0514a0397322fac5ed8be917ce1ba409a44a7894e1e3c58544a795122c2425388990d8e18dcad98a790abe2b8c5018afe894f05dc5ba8df70d8e22dc5098b7714ee56cc5b98b6d0736129c5b74a8997322e245cd8df711321b1ca7b855d16ce18dc5cb80a508be56cc5ca49258ff61acc44d83d1124a2b3442c85c1160204fc00d8559090e558c543ca490fd52a0e1c98a7d820e2612492c9250d6529e658494f7160129de5ba94f716e124960248b088ff724943ce8afc82430ca44c587fb0fb6198c0904a03814a117e23f845e924b0f442bd892502fd26d64da8afc924b1acc3908a028f331bf464246b3960e1e641e88acd16121acc46acb070f262c2a359c6d3034a09bc583801b15f61b9458040af8a7a14dc5b8409586360a041be814101ea03946c682b90d66025405746578636046438982fd0c1e13ba1e8c3d10cae05c457e48698b5651221e8c3d10cae05c458746f189fa1bc2317c2a52056431a1e8c17107a221a431781e912bd21a60b8865707a22354317816d10d21b4c1e8862f12bd21a600d85591856249423d858510d227fa46ac57702e209bc46a43d187a205c49544a758dce2cb21e8c1710cae2cec32b83d11be61e921e8ca6f00360ca43d2865f0d8e284c9888b1f07a22cba537c8b70f4929b627a84fd170929a637186e916511bc627a8bfc8caf195c37888238f3e2c62378c657076615ec378837d294e1e7c05a8e63158a07a4283866715e6062c7038c74840b1a9410246f18cae1bc232dc8230b09195e32b865b1be6143450dc7971639196e32b865b15f201244dac7971615196e32b865b15ca26d40b68ab6936b14f43cb8b1d0aee1b0400d8b130ab213d4465c9b51881196e0b6865b009256b232dc3b30092226431b818d13c1195e32b865a91531be445446cd86521b3450d95af0eaa1d6c14286170e3d196e3ce8b1a8caf0ca41d987a51b420cba13ec66b119509e613d839129d22eea05cc56b0ebe0e5c0f2836518821f7495588d70cc24f649e5827904fe09f408082fb0dc21e0432d8657047202e20b2c39702c90bd617a81c503be3eea533ca9d26e217643434a63a8b24e4c3434a61839a405a52fc10726be342a52ec27b035232dc083935e840f0da43ae88cf040d295e1918138949f293c7819187039a44c24e4c9411391295619e918294a300440068122949f293c0e081d91e29293e8e681bf1ecd292e5258a4f03ae06f48e54a4fa30a072c8974a4ba46a454c0e091aa9283292c4a08a289497106421284271e71287e7a9955108263d0a4e4d05d1ea126be02883e292a734b4acd48c1918200223c2d2fd0f0a148428b874b097918fe30280aa8b37166ca008a2a894f041c3748a1e832b1dfc8a340bd867a2a9a05cc1e506ca272451793cb0c7e065405e80b9094d24560f287d786d627223d6c7ad10261f5a455c507251e02d4302846290af1914325818f0d2227c21dcc50707de0ee2256c56b09590aee2a18281279e0aec07086a511550b7608382dd196d1c3e39591468d7b0ecca6683171801012e1c18555289e012a1e8c6bd10ae0f4235fc5070f8251dc28b80b2838f141c0e389570bf216bc35f955e8773141c231815d0c960ee40c743c392a645ca137c9af07850696283826f26f21c3c0d2448b86c2122a0a7c14f285a2452523c305053d290e1358317076d071e24681c691eb549c62043b987724e420c3c48709f223d20c2c185030e19822b0c56128f1166e29f84790b351bee33587c10df634a21e8c56108f20f42396c4870e5929062a584bc941b283465b4a3f94da28f64128a3894771874326868e94730e2c1358d58946f1fcc2bc4a358ad211e44f94a318772266a4e1c46b1f89267e13d8c4c8c77063c973423d8cce08f231cd2ab104a0c2c3d7448ba89a0c446cc44898dd22a3a1f6c1e7073e09d41b9889d0c9e232428f899f2845028e4e187ea81431fac3f787df119e20743dd86cf29ca122424580a30142115431d863907da) (q (ReplayFast.packedGroup 6 0x45cc3f788070fd61f7c0608397027e23f4595890515ce2ae43ae81e504ce26348bd94e91146081c120809f04fe197432c863d0356038a0d8cadf15a22b345658ab106d206c216ec37308b50b4e1b987a2854309ec1c982dc836304f43ff415d82ee02be0d8815d1cc602bc1508b3715760b4c5988551115622f431b8c7515d10b4e0c3823b003644a458f42a1868a1434360801b0ab62cc455d88cb15d10576150912902ba02bc0d883b91856006c1f78ad3166e2cc429b818715760e0c35f847b098d0a860578ad3163e0e4c13d815d166e06c43e8801b0d9607dc1508ae8856708ec59842a195fa2b4c09f857b1202033406087eb29d205fc4d88d0d0a062cc20aec0af03620d143608337003614e423d8ad3163e2cc427a8a82815f06c43cf80af12de4a3c05a8e630c0a19541698b07158a057459483b929722d3405b944d0fba214c159415d8a0e09ec18283ab0d4a05741508b4c87570e2c464858115e50b4e05781b1068a14344b78337065e192c1d5801b0ab2187436080b50caa4a3c3708e6305a60f145738ab911962c8a1d5c96f2a550b4e23b8cc0815f1e7c0d88507015e2b741698b2922520fbc1dc801b152a2d341d58b0728ee1c6c35f85170c960e0c3b98ac50cb71a945b843ab8abe0a2a169c3050f3e02bc56e82d300361b2c0fb8af307862c1a169c0af0f3e0c1413d8add071a32dc1d78a8f020e1fbc3f686e10f7620543e082d3160e26f411b82b2815f06c41a286eb0a1a1b0419b801b0ab624b429c83ab159a2bec580847b015d0eae4968513075654dc134828b09ea2bb21d5c53908f60eaa289cad1110a2c8a1d5c35d060a0ebc1db8ad7075620aa27dc77b151d0f165298d8b060a239c32843ab89ea196a0d8c1b112bd04ee33587c1075a09c40f38d11075604eca8e89fd0d0d06c60d8807b28fa1bf443683c52a5609dc14682da878b1f6c331898b0ae6188430e83c514bd0b6e3a893fd12a906c631481b10036156498d896f251e0b6c370878509f613d436f832f0c3a2cbc598851307b6540a36fd28f0dc21b7c3ce89f1161228e441487be8f0b14e43c2847b0b0a221c4088afd13e21efe183817a8f0b14e43ce847b0b0a27c413d8311110e2044a128b08898f15642c28887255624020d8c01b036205b427a8583098e28141d687c10cd651dc37085210a2e27c413d8785060e54323c2d561060e1efc5dc8bb3171603dc5a9864103261e1489a91530d0200223dfc28d0f3a2e445778bbf15021a949bd44c793e21efc40b8307196e1fcc09f827b0ab254342638a5d0af22f7a40bccb70fda20543f5880b020e0e4c13d84fb151e0ebc18286e12ab60b4c31081a70eb21d4409b86a50dde291a3dfcad30f3a2b7a0d8c01b036225bc50287c10dc211ec4f8827b060e5434ab0827b0ab2543429c858511221efc569865186ba4eba0d8c01b02da06c423d85590ca227c40d48307102e469c3708ea5036506c623d816d003615640d88a7d0ca314e4328858516d60e34443879d2556229253ec9f103520c0c40b88fd0dc254e48cb812d27b6030a4f8cb2b0f3a2c7a40bc55902f614e432d8816836305b400d8559036214e42c288872556558a328cb990f3a2e4a0d8c651051a04b4099813713e206cc9ed81b128d2185c53e49f1819a0dfc1818559051a15ec4f884830cf61a0caa1821727ae055c22385170a6a154c1f487830b0a1b84443881110ca135c243817b05162ea24f8d1bf20aa3d4411f81cd251219e4942465184ee54ac2bd8651026e47f478f84830c4207348ff4651aa56465c0d993cd1345126e8e191b108463c3a076c36b0a7202940a687e3109e1f9c09e849a805319440768028918f09b41168193066228ba24dc53d0936231a4abd43f22f5215e13d8b66868b262c1308345067627c442b951712ad232e27a853c80431484010453d8a7a232a3ffc2670ffd206e0c9827b060e2d9a3ffc19303ca1d741c8827b060e1ffc3b6881a96e313d447048fd818223f24e9c1070dd2274a5b7c4fb13a129761cb8a5c93a314f44e84233996e041c09f835d075e0c1413d823296db14e42ac8585130a221c444810725561f7c8b980a316da2f54a028bc485b70b6c9474b6b8ab2161444392ab196e0a2c5e948a5996e058c0608bda910b13d4145c539051521261d18377113a193c46485171332229224dc49b110919b64248be1072230322fcce9d0cda17e252fc6fd12421f6a47ec1a904f60c1c52f461b8c3623f252fc39314bd2d9e1b3936c96b30e94a394b57871a08b2154c34d055128be1b58a2e94870e2c52149f38ad227ca5aac54b18f52d4eaae819c948f0d7452344a78722129a556c38d15592d261bb93028d67131435943ef8b520fba4f8c6f713e12496146892484670e4411948678aa6219a016c76700592cfe00d8ac9090e1d7c9f242ad855a2cce5db82011f210ab68c082ad24012c968d881cb24a123f638088fc962b04cc0724ad986ca064c56c4b03a7b6474257cc0f716d12bbe0c98ba295b30c1c14f4ac1867652ea556c39b072e2f8216bc13f020e0b5a553c0c115f92a965a7879b16990ce613d8339196d22ee18888ba81bb03fc0a280dc95430cac289cc5d065d136e5648abb0f2a2b12184d10d251a133493642d7872209ec2ac830909fa1b9c13c82d70a26136a0a7c835029e2d8a49ac9430c69) (ReplayFast.packedGroup 6 0xf142ad81b5165e1e5c5a342d783f2027c95441fb892e0a420fcc0af02760fb40bb8377051a2d24a7e8171025a0c7c485827303f607e2110c75f01d907ee24c80b1013e0a344f581fb0c6e518cadb85190a2e1a9450384ed003613d427e8b711666272a0fcc13b015e05dc1bb890b07da027c0fc81fb0c6e518c2a8888b0f262d320fdc3ff0f262b1463a8af283f3027c09d80af0ab605dc1bb890b07da116c55f853d15d904ee04f87a505ae02bc1cf81f902ee242c0fd833d06b604ec00d88b1170e027c4eb836913ba039c13d830725ae255c0c98af482770b5c0fc8177170e027c4eb836916e204ec35295b3067107e604f87a502ee07e40fd809f0f4907ee0578373013e242c3d541f9813e1e94110809f13ae02bc00d817104e60e7c16b890b06560cf419f88b107321e3c23d875f06ce04f405880af013e0e9c57a89ed13ba4aac052839b18ea09ec9e58661016e07e40fd825f1f8e3e74332867712c10e6604f8b6515ee19041ff42d7813e1eaa110c221015e09cc1cf809f0f560e9c485832b25560cfc0b889ed27964f6465b80b70202277412f8c7f18ba0b9a110c09f1592027c2ac87ab16ca20d457b86411d2a1a94ad98b6f1389084e18286508413529431b8c74829f088400d40af815e05b404f82d7015e05c44da857b294e14e41e3813d06ce08241e2944d0fba053c3af855d28f2006c365894513c20eac0f29408829f027c16b80af02e20f1c4da857b294e2cec226814f00361b2c4a289e12ae226a41d5414f813e0f1c10483c5289a1f7c44487e110be039c29c855909ea121c5b8858509521a9422888c9029e2782104c09f078e0d9c09e857b294e1504a5289fb13c218dc1d581e5029e1d7c3cb94090fba27fa0a7c18d167502e653a8b62815f0b5c3b1809f051a15ec05c94a713de26d40a7814104b6521c1c1944b1bd625642d5859f0b52185c1e285390c6e27840f282a307620eac057801b07fa2c5400f82132a3502be1b28aad09ea32dc08380af0fd626143af8e31100255c4229820885470c8c13ec2c70eb1053e98d80b982ee0b5c0a794f7013e566414680b915c22b345588ad7073226b44ce87dd15aa235c4bf86e11ccd02e60a7809f2b320b5c3b580b916162ad453c875f133a2bfcad986a516e21b2c0768ae28173053c16b94f70172006c365894509b2027c5648b5115ee206c59640b9872e0b5c0a794f7013e56641f780b904fa2afc4e98ab884fb53dc13e899d2a5211f459040b9813e56640a782d729ee0fbc262832b027e14e41bb828d054653ec058826529fa02e455f8ab309ea2cfc0c9858508ee11fc55e897f0c4225e438186f91f4e3aa40c78455149502e6151839d065614e405c8aed0276269423ec65b2b6502e609f81e50172060451743ef95922d444ce84f511c216645a3414f82ee0b5c04f88d513d6053c365959907de131c3c9847c898f2b24445853d15ed0fbe29c82d7013e23544f5814f0d9604fc1bb855128c618dc26383ff0ebe1e4c5628b291c7a2bcc1b386cf03ca519a0a7c17706ee027c280814f09fa1e4c5628b4d2a522ca20a7c09f073a0c7c3be827507de2b240a78b508a030ddc44f85512966027c1cb84c709fa1d7c3c98af3165207941b280ae89fb2d8c3e88b2c898f027c1ce831f0efa0fbc1328ac9122a2bda145d59908fa1e4c27e8ae105162c2a23ec97d16c5116e44f855128c618dc1ff8793158a14f457943ff95ee31d456443ef827e1e4c4988ac501722bca1e3c9e515910f16598879716a10eae5968797163d0e9e29c809f13ae1f741d386ce85af0b5c04f81710f490b5e16b809f02ee1e9216bc09f05421fac3ef92ab13da0b5c3d587a513ae14e436783a705461b2c47e89dc874f20d43c789d515e90da65a7878f16a10ce623e89c485af2c2c3c78b08854327b44d9878f27960a7e0608b0884ff415c82a84cb209d09f658088fd164505760c98aec827715641ff40af827e0ce204fc09f02e202ba04fc0af013e1dac09d815d113653dc375850d074e09f456b8acb15a2206c558427d8ab6006c13e8ab511fa2ae213ec27d14f254a457d427d91fa144a133c07b04f90576057855b0276027c0bb815d15a22b74558823b15ae227c2a889f715950576057817702ba0a7c00d826707da09fa14fc1f7038e2bec5838ab504762c0213fc0af06ee0a3413387c116921afc37083031332543c31b8ae718ea2ae2133cafb0fa22c1a0aec0af051a099c00d815d04fb212450c426793ce02ba0aec15d15662ae416b8ac482bb14e48b987eb0fbe1b3c71e84fd051504ee05791290036156c04f8377142e0ee419b831f02ee1df450c826502ba04ec5658855035714f4558415d960e2c040c38ab4827704ec536828a827704ec579818715d904ee0f28193145d027e057828d0ab6027c0ae81ab0276081e4e69129003605dc4e7875716c206c627e853c835705744db809f0ab61404071839702c61fac057831f02ee02bc50c89cd2aa6273a0aec629013f02bc04f88a7136e05743e081f70dc2006ca8782a10606069c13e415d813e26dc453855b0a020e4407181630fde201c0ae84a7139905764db88fd0d95038e0608500813f02bc1d1809f04e60f1c19f86fa813f02bc1d1815d05ba14e444d832b0362006c04f8b092ac62bec57183690fd650e4183819310161b84a3a829e813f)))) (q (q (ReplayFast.packedGroup 6 0x4a66fb813a81fb05dc0b68095015e06ac07a8845027603f400f814b166903f607e81290202007c56d8b4b0aca121c0b2413b803e2d7204ac16d012a05dca534095815e02540bb801f0276007c0d881aa836b007c0d8cb5d03171b4c5a5413b911e04d204ac14f012a02bc09d80ed0ed612640a0818b06f603d41408d8d063654cc6b085b125aa36aa09dc0af027606ae00f8b16812b02bc04a814f003e1dac24c83a90356062c0bb8bf283570dfc07a828106362934a9982f92a7635bc10f418b803e335204ac095029f007c56d8b5b0dca2c9a04ac01f015e025400f8deb180504ee00f8095812a2d72057c16d015d03169a1818e815f05e400f8adb02f2007c09d80af018a052e3c88b5e827702bc09d80c502f2007c582875d046618a4593413b82f20314057801f111d02e653480b8826b007c59a40ed803e05dc59a40c5803e03140bc8b04818b05e400f8b5d003e02bc1468adb027e03145af875f0f2a2d6c6f5804b15e203b459381070dd20c1413c40ed803e2bc41d9832304ee22ea062c01f1bd62bc413480ed066e0312076c01f15e22d6c18983c281c714fc61140c5875e2c9a057c177003e05e459a40a391f6003c3e9407baa622b4a024c37f014e4b1a00fc049003e02bc2bd94a7014637cc6fb86c711321b4c4f08637078a0ca445b93110036156403d8797106a280a03dc4f50ab202bc1e389d1165d012600f80af0f49007e03d801f029603143cf80e3159e012456e40e3818a1e740a5807b15bd03160a5807b015e2b4a03dc0e30b0601ec057857b0f4a529c0518df3141237dc36983ab116e0ca400d80c50dc206c2071c07b015e15ec3d294a7014637cc6fb86d313c214e41e383c5116e006c27a813a814702bc00f8a1b161d01ee071855f027e02bc00f80ed009206d403d8a050036028c09a839710b20ca40a784f5090e062c0b089510fd61b840d5879d190a1fea0b2c13f02c906d607180ed009202bc00f88590242006c09a814f09ea06d405187c1288e1b842dc89f0836b062c05780ed01c6048400d804910b2053c24381350abe04fc1cb81610fd61fb43dc898f03561e7457a8269142506ae5248b38831703b407181210036012442c814f090e13d409a853b0abe04fc2c28985110e0ccc40f414f815e2d3c3ce8b30826b02bc0808107025227c2076c0e30abe02bc00f8b0f0f3a2c6c37586c1068a028c58988850035038e00f80e3029e22f428b947701460e5c2a8853500f6006c32788c90a0e03b454a81a5031604d433381070f0626142ff84770d09053e0a781f70036038c07686d3034a2a5423d8135020e0e4c0d541b18726058a0a7c01f0146038c05780ed0da606944928135196e1fac400814f01ea512c0728637013a06c459b86e5166106c63cf947b15e5053e071801f014603b40d2892504de1b4c54a814e835714e44c24135815e2ca43cf8b1e81db02bc00f8823161d038e4af80af81c604d4192877501da04d400f8a9f07a202bc4f5413581da007c0b88ace81db038c07683250eea04d20b1ccb7020e1fac4a887df0e2104ee2af85852aa6222209ac0ed153e24940ac80af051503b607180af003e2c743c98b19137e05dc00f80e3015e2c743c98b1915ca53dc589875f0abe03b455b40e381c602bc3d581b7124a0dc400f86b30d9a0da424384f507661d4c2ac83d105421fac955885d110e161423b833912fe1884ad982050415038e057801f13bd02be0bb80af029604d400d8539003e038c28680490d8204ec57240e3815e052c00f81350036038c0b181ab034a050c5738af315961b9457641ab815e007c57282d304cd058e44f86d315c904d60a5801f04de07dca2e8acf0c12028a071c0af01c607d40a5855b003e04d40d28a990146058c0a781aa82c713142bd88d0829f0e5c23d8b6c826b007c55b86f10a79038e2ad801f0da6071c55b8b190362006a057c0af1136006c0a583a305ba0ecc00f80e315ca2b2c0db832710b2028c2e086e1070e2bb41cb813515cd052e00f896f07a1038e057889b0036038c29c813b88f615641d1801f02762b3c56b81b7064e189427a84870146170437082650b0a07945688887072206a440288650482090c23584d68277156400f813b0fde4aac40388870b0a13d43148b13164606dc05180c1094d04ee00f8cb702962c340db813a8297007ca23813ba2e6028a071c01f0b7621645508b0d156e23d456740af803e273c09d8371064a2a7c95e8171143224940518265136e156c4e681e5072e038c05781630fba1fc40a5880901c2129c120814f114e069c140954d1ac1053e09d80fb153e05c44db80e3003e028c1cb8325143227341b892bd04ca129c9ba88a70caa4f3c99b8b8f254d04ee00f8a1c815f156c4db81f5255632dc10388a6813f064c7d3401f815e04ec16b86d1013e07e44f0809f015e04ec0fc82d7036a05b43689599290e0f1429c944b0c6e296c35c86a512b2096c2aa81410ec615ec23d814f013a007c10487971406186c0fd4209813a11ecacc89ef0c6e15ec59d875f1846117c2428b2f0c360a420a7c0e5162a03841fe814e836b027c0fc83c704120f14a2687df1112209c0738539015e04ec16b86d10ab611ec0da85850c4213d400d8a110756088413d853906ca2cec1ff8213060a07fc4ab4209813e07e41e3813b04120b5a0dac09f078e) (q (ReplayFast.packedGroup 6 0xf1e1e183c5084a10347a343c58852109c54443c3943e5544215841524c90ef61de8ef903c245aa1dec1d703aa3d1a1d5c7b724450ea626584cd22350e9e19d8de685830b8c16082f98bb60be21ccd2152452114c7ef43538d5e293a106c35304190e5e52f851926c50206040812516d10e1e2a68a0e870701349ae437fa362495411f904886f70decae48f1e86f713cc210841523c90da6a78836923ea10ac8fb4369882a105c8ff435b89c61fe42994351aa9e21aa19cc17315950cce139824285730d4402182b8864f185c30e8647058e1692051c327294e028c0d2818a864f04d40ab830d04a50be602883e685bf0ef4406834885bb0a141948da8819f033c4a242d78c1e20ca150c74704f10a4650a83f88517107c41792db044d007e00f8a6483a7007c0e94279803e230a133c01f1251094e00f8b268487007c5824233803e1e82113c01f0a11089600f850a8443007c287421f803e1442109c01f1695084600f8ada8343007c578416d803e2b0a0abc01f16b5054600f8b5e8297007c5a04141823e05040a581c121e2133490f414ba34613348694141a45607048d3411fa29e094c8a5406d80da348a088cac70f362b1207ec6d90d4503de05693c881e70b9c4a1825e81cb1d9c3b480aa81c7466c79181c923bd031619d901e814303042b285490eba04f4050917281531b149fc94a4814f007c3c88b5c813704dc3ad4049803e05b40bc8029009203d400d809b1b362be43528af115b6029c5ae409b803e05b40bc804901362c5c5788adb16ba2d2c35780a7979a233495580a722e62c12053c02901ea006ca3e814a8137007c0bc80f5003600a44ac809b1682296c1fe874f026e120c016409b81ea006c014861b04b501fe03f8b9f0d522e8a03fc6ab0d5900a60bc802880971d7c07140298096084401480f5003644a4196404b805203d400d809b162900b64e48941005a28a420e9250805b10a48cc4029803e00a407a801b022200a40168211003e012407a801b03ee012c6cd87c7014d00b60148211003e012407a801b03ee00b46cd87c701f9012e2b9876502821b642a980f7091a316c25785df07820682016c5730eca050436c855301ee123462d886707b612bc1e08a1505be055a014c0a301ea006c0148131018900a652d944b0bb203d400d802901e604940728efb18b652343118a5b01ea006ca2580e51df6316ca46802d01e6012c34080a88097012402580f5003601fc08f883081e7512c3228a5b0bb20e0c2aa80f50036050409c80f7105a523436d80b30926522426084830c4602a610980a8805303d400d944b005218642aa83830c8a02cc3388a15294d00a607a801b00520494062c0e50137529c016c57313620312014d44b0c8a296c2ec804900960e0c2aa80f50036050409c80f302a203dc2e6948d0db6112c22380b30d361a041fa94890052087c0f6802d01360954317421f80ea44d478b81d923b9084e4e489412456108c90841fb8586288208fc117260902a600f80a9184104465f79129042103f605180a68153007c6228795188d029ea95827723c1028e00f86bd185a0c545f9407f803e30845e788bb17ed01d600f8b3515e209a4582404982ee03d400d811f06fe05e40b6807f0222079c02483bd04e2315c11380a902a24d5c03c806d00ea21440514049822201fc138816d01ea006c053837f2a3a4c4c9ab80fd0091044603f816d0199029e08b807909dd028e241896680ff01fc6f5814a80ff07ec07a801b023e0dfc2b986fd00fe028c0928111014e055c28c84e913164c1203fc0f50036047c03f86fd0ae637ac0b68179022e192427684850d4223fc00f8b0516ba2b6c5a5875d027e15a4640407f8dfa15cc08c8b792b4201fc0514209825a3212103c6e1040b007c5828b5f26662b6a0fdcdeb03f6052e0bc801f166a052c5ae41fb81ea006c08f85730dfa3744051812d0f31028e276948910fe125405141f9997a02aa08fc179023d06d60da91dd0e7e47fa0dac73d0e76476a0c5c01f1171047e00f8b3516b637ac3cd8b5c81eb05dc04ac16d003e036c0bc8adb012a03d408f8b27020e159459a8bab036a2bc40c5952f02c24aac412826d1ab106d600f81b502f22cd40a58095140a03d20dac18b02f204ea0c5c0db1bee03d600f80f502f222e207ac0db01ea1dac3b1816d01ca06d40c58281063629ea0c5c01f01b605e40b6814f031506d606d8179012a0504456814f036906c65a28b4f07aa13dc1f5923c81b705e406d41298e6a4a5206dc01f162e05dc00f813501b61e440d88129012a2c9c5af8a0512de51dc3e08af115b6148437081071106204c4058ad90d4a1abc9bd8b4a836304a409a80db012a1e4400f944716bd04a600f8135111e036a07ed4290449036e00f8b5d025203f406d816d003e2b6c2448b26825305b400f80fd176a04a4604801f2862267a094c01f185e036e06d8a5b2896096c36186450c2e0a8a07ec01f01b6025407e812918ca2f0c00f944709f63062094c095003e1bac5af40fd803e30bc3758c3081b703f40948134818b15540a08a5b2896523406d80c48253007c3ca8b5a81fb05b400f8adb16ba2d6c5af80fd0fa22c9a07ec3830aaa282c04ac179003e2c140bb816d012902be27b83d52421025600f80af012a03f40d58129164e007c56d8b3506c632dc0b2d2ab1479) (ReplayFast.packedGroup 6 0x19bca4b84df2a560b6a0d0c1910d8605ec339944b294a19dc33d94fb034250dc240806507be37040d380a7aa56029a0d3c94525d9029e053859506ad06863398193a89601d20c8c6730ed64f1c00f817186464c440b8417b8d8624ca0b8d3c7090505b613884810c4231244788a3b13ea34d20b2c1791579055e55e8ad5138e2c841b08aff02ca45ca097cabd025e2abc57f412f825e2cbca1b8173288a05b46ef815682db2e745168bc682af05cc4e38b21060a194441387df289a2b5459e83af0102006a09ac6c3278d046e1f195e507c1029e1f48357080e104c8f5409582ee01d6053815702da01d43c6815080eb04d408d82530146025403a8211014e055c1d1857302e2090c066878b01820c3c0d48325205d05c604a813506e24ef20b6c11b003d04d608d801f02da029c03a80950146046c0ab821104a606ac09a827b06ce0e4c09e875d0f1a05441d185730f0e1b84386870702e2206404e837303ee09d41a482430456078c3d641718fba20443df81f7048504d60d0815704a606ac13d8211072604f400e813b0eba1e340a881f7048653ac8b9411b814644a40a88095073a01d410880a702ae05b43c6813b0ec6548409a81a10236310418c888105021bd43ee82650666078c0609348826b0254051912902a2029c0ab878d02760ddc3d1411b814e055c04a816d014644a40a8878d02760ddc0b881aa81470254053815702da006c0518151023604d40d581870f1a084c09d855106ee22740b8c0b129fa068418a80a503260c7c7cf413582ae054408d88810666099418c83710f1a04ec13a86d30342084c1b581e509f2121c51781910575046e3c6801e8147029c0ab80a302360c540d5411b814e055c08d830f04a5028e00d80a30356025403a8211014e055c08d8253196e1b9c08387ed102a0b6454f8242823702540b68075042222041698333145a0682051c01b012a01d410880a702ae05b43e8825301460b4c0d082110036055c3e8825302761aac146831f0236090c19987c10cd6298c53391568237055c09d86ab0036084413380a08147029c0ab816d00ea08443e8811b04a502560bf807580ea25bc102407582e211ec0b8813504860e2c03a81a1012a05b41b080a701460edc41387df294e062c0f483b903565134109407582e2029ca53817b0426025408981f5036e029c0b880a3026a05b4a5c80b712de090c03a838b03ca1ebc4128827100a1f7c120944d034e0a0c0d5417b812a05c409a80a702ae08141dc817a812b05c40538094836f029c0b881b7012b02540c541b7814e055c0b6831b03560814894801b036e061c1dc8212840b05c405394a6836f05c409a80a702ae05ee3cd813a82370ee48948213030e006a053c1b702e206dc053811b02f608140a8417b826a094c502832f251e1b8418585a702f5046e0db822d1c82029c08d82070da21504226422d840e04d409d82591c8206da103c171036d029e0b681a1036e04f4053896f065e39041218253003e1d740b881350b5a169c0d540a7836e05b40a88171026a081c1168a09014d08b60d0838f045a06aa103c151036e05c4102c1350f22007a0dbc28902fe06dc10881510462081c4bf814b0cbe28d20dbc17f0656084414481510ad60e6c0b6813d04860ccc1cf83cd0276242c0db8aab0356068440180a51882190419a8e950fba1f7c352826f0eaa094c370830704090a26108816d051205fc1958a2d14320682144c21102da090ca3e8a05288e006c0d088f504a50916a2692cd048909be19f833d073e15ac1cd92ab11ae05849e58101016e0bec70c940c81fb04643858289273203f212cc79102a108ee0bb8048840b236c40982d4829f031412c414394760b9c49d401f827600760a7820502e2007444f83ed042205b41098243003e24440d5401f87da05c46f98143003d08160d08205153205dc0b68171042228b4121420583420ddc12981ab02ee0d940b680b109ae53f4183819310363e7c109832b0aa2055c3bb86a509b251420a7c205012b053c0248095003609bca53414f87fa529c45e855104262324352816d026a094c11d814f14d606aa11dc8bd0aa2084c0ab825303d208ec0d543fd834204d40b680a304a60e261c4956e840b04d4129830b026a0ff4102816c87fb37dc0244205829208140d583fd119215043528a6b04250ff60d08389045908166f981a10d8e1b4c1949311042602c426b957902960f547ea401f803e08120a7c6d304de084c0a7801a878f09c497943c594464bda1e1c3c3078e0f141fe8f4483e7168c0f944d9aaf6203a26bc0a502d9131e240862108861d6498f900e8983188424086070c0a25c44d344a9893224aa253c79b158d126655180512b6912262449099214e107c8524489891242c4203909e8913104c24444979ff23f942048fee86af47fc1ab91f48913102484e447f8c2e1874072447d9f963e047e48fc305171284145444d88f604d40b6844d0426122c0d5447b826a09ac121445f808e4e9a22dd16707c2011c09c435d86ba483c908842524250d761ae9225083648aa1aec41f0832489a0bdc1350356090c129835d147220a40bd44298a46162a0e0c1c11dae40dc0df9024838310a476681c11d9510a60ec8a6087ff0ffc8dd81bf22d50ffe0ec81cd224d0ff61e3840f1eb50fbe0118c8a87a30024ac994ff1e19))) (q (ReplayFast.packedGroup 6 0x370400980f10322041c7cc8f951f2e09e47be4013815e1dac00f944500aa015c0bc8019025e50dc6e080b1026e153449394a5002602a40ce8681091e1b5c17a895480331dac057801f0a9a0154195943702f202c40898133026e015c0b98019124e1b142c794a5002612fc19d833f0d0250749878369001a54749a9952a803315343b180f1005a0abc2c383f90b5616a400c4113868232b497340f187be553c09a405580ae1dac057801f02e650dca22806f02fa05e40a0861d0c2e4e4c05880f1182219f4341811307be4f1c4d181630d721d24055804f023e05ec02a9488823f54ac06689d9023e47b48f79191226e40e41018c42823f54ac22c88eb018240fa078c11f0ed602bc00f8179286e02c40a086170c3a05f402b854d02e6511403785910b16249c00d83f90a460f7c0b1818f0cfe1ae407887770dc20cec19f8d292a56069c098819313b207a427b891883273f1c7e484191f85058e2a693c725ce1ae419f887a823f1dac057801f00ae05f40a0816302f250dc0588dc102f6249c00d8b2102e6511408f417b80ae185c3b580af003e0fe400d94370cfa1a0c08993c72a561d247e48fc509963f4a0b1c76b015e007c02b8179288a0504a1b939302fa164433e80b10d06044c6e089a32a5631aa0a0c76b015e007c0bc805702e650dca22806f29524c7c3ad87590d8602c41ef81ab028204ac0b1801b0d221914027819f00a9058e26286d714a2064a0a0c76b015e007c3ac875b0d8606ac02b94a902f60f7c2c38179286e02c4370931f02fa05cca228721036e006ca0e86d702821dac00f943703c612240f281a1092e07a441a839b02c62ae40738b0c83d316dc5918a8f1661068627b81a1020e2c8a0f2c9d915622b4c2cd8ad683c72c846e0811f823e1f749558cb715a905060989493055e05020dbc0570ed602bc00f854d288a01bc34887010c8a4b9c19f86350a5213ac97b89168357141c1ba41a1834243e42039104834309e420990f482f71dac057801f0eb61d6498f8173286e51142c886430dae05ec528812b032751fc77f417b8ed602bc00f875b0d8650dca22819f00ae1dac057801f0eb61b0ca5483df0eb21644a0e931f0c861b5c0be801b288a05041ae88c112da075c0de91bb080a46ca0a0cb2102820c1c1858bf080af1dac057801f0a9a50dc03784810c420f242c886850c9619140bd94a90eb61d644bc8057098d05ee2c8801b02e6511409b812d089651640bd83e70d8a2d520bdc44901a634b4a8e860b2a8605ec0c984cf1ede3d642348eda83273bbc77484691d9105ee0bd81930342133c0ec91328343435c808846921b9064e8e784cf21b505ee0e6817b099e06fc8c4417b837e43320b8cec7099e3aca0b5c16b02e210ac210909e82e33b8c20f8ede82d742c47708423213900661fd801700322572089c76b015e007c2a6806f0cfa185c34192e7067612ca057c0af0c8a192c15181130a9a02bc33e8617031e42fc14e415d957a2cbc575818d15fd044e0898321015e192c32282c7290653ea089c07514120122057c32300de02bc9b981a1117a146c65e80ab0c2e09f2057c0af02261b0c0c982a2822701bc0c981710d0902be03781930d0a05ec05784b70ee60cfc53f40af815e512c2a68074815f01bc02785a903261a14a2594a514124b9ca31833f0c6a14a4057848302ba05fc098811319de021a0aec48302ba05ac0bf811314ad05aea928a1125e10576223959b02fe0c8c089845e815f01bc973946303261a140bd944b294a282419b8481015d047e55e8a2b0ae902be2d083df067e18d4291804f033e0c8c13b833f06760cf413287590e0a573400d80af04961ac417b40af8162098c462816b0356370441a82af02621224057839b071e2b4a057c11f15762adc55f8311015d047ea7380e71662122c188815d023d06ae0d58fa31fe2075c7eb41ab835613347cc8f9303ae3e320d5cff91fb6075c7d34193834205eca25806f0c3a1a0c30b80ab035609dc0c989430a9a10a431a41ab8c3a185c0d080ab02f601bca3195b704e60eec190851b0e9227e41a6863483431ae414e85190ee5064e13b83a503de18d428d877325ce1d3c3a4833d1c0505eea25807500de1a1c30b861d0a9a4f1c97386b90e9e1d2419e833b067e02ac17d89f904be013c358406f80de05ec30b825b00e905ee3b5806f003e05ec3258645054505ee0378192814f254c678406f835619d4322864b0342029c2c894370caa06dc49392ed07be078c037817b02fa15342c58571288a05e4a9581a680df0f0c2a6858b0ae2190c2c8944514b601bc3a8875b01622af46e0801b058e04b40998b2103ca241c506819083cb29147c381df1d61078e0d581a103c61dc404d41e3834215342c99500836f06ac0db87a70d8a1ae4260818e836f06ac32581a1014e1644224844b1b1216d400686b9263e2d54ab541aba78e05ec54281a1014e1a3ca1b82768343029c2a6858b0ae21644a1b94450c42185c33893930cf2249c976825b278e2a14973874f02f61d2419e833b22ba27e4a19801b2a56069c098812b0341069e1bd8abd15aa2bac5888b57165d0686a9583a1144e054c0ae8bec83232e745d888c71719029e339944b0ed6068400f9437090201946e0854d25ce0d04a5281910d860f7c542817b113219dc33d80a725da4e6c303856d068a) (q (ReplayFast.packedGroup 6 0x5b40098b390a9215c4569856f16760e6c3af813f0ada006c2ab82a910321f7495588d7103e4f2c26984c90f0211a42c38ff68553004c59c8549003a15c4569856d003605b40838b1f064603d459885170a42029457482a9293a0c9c151c64705450aa600e80f5166222a42b78b3b0ae22b4c19083190462197c06080cd0552417a18ccae906320072190cae9003a03d459888a90ada006c2b78b3b0ae22b4c22a88dd06332bf4182c587028505b60098b39060a2c3c1b785490292007407a8b310ae22b4c2b78b3b073615b400d85570a4224349ec95b10fd61fc407087df1096233c46f933f14822064352876f0c6e27fc050845515fa09c40b69412860b03d445f8b3081eb00742b6801b090e15c4569813f0ade2cec2ab8013167203d454393d881eb00742b6801b090e15bc59d875f0ae22b4c09f855718fa00742b88ad30ada006c0838b1f064604042c380f51576150c243856f16761d7c09f855712020e9428a8c7f0fce050c4ff40a786464c443ac8703014d0aa600e856d003619542b78b3b0ae22b4c5068b1f0a420c6445483050dc24ccc57e866505ce0aa418fc13318b90c6600e857115a615bc59d856d00362cdc371933315fa1994334846301d90c1600e856d003619542b78b3b0ae22b4c5068b1f002622a459c817515fa0c1499941758cca19a417383bf02e90c1600e857115a604fc2b6801b0aae195457e890101821fbc3f987bb06090c5607a8aba860b15e4268847485534cfc1548a4085f71a5c31f42a98c0a06220a3c2a90f664a720a2c147028a021a17ac74d10fd0b6e023811a85b3008c68342d58a3221fc9ff85e685a70974a9542bb808e01dc1f042b985720aec92781f125150aee10281ef24ad0ae693a924502f649aa03bc54b00ed0abe8bf916b03e24582090c56d0242509a154c4cd0996447a14ed1eb23ee07c48ff4289a3d208348f2428394de48f213ed19704eb464c0f8919084e7100c30a42278806089a110c403044109be20183d8843f100c10f426988060fc202bc42d00ad099e210805684c3108c02b425b883e015a12cc47900ad0956282805684a7107402b42438836015a120c3d700ad08ee2138056845b13fc02b4213882e015a108c41500ad083620980568413104402b4207881e015a102c40d00ad080e205805683ff102402b41f1880e015a0f7c40500ad07a6215805683cb109402b41638c26015a0a8c16302a1050e138814283c70d5410641df8c620d420e6c049122506dea3783ee83570cf415440db851a036a0d3d2030cd906861a182b8833f0e1c00e419d81ca25ca0c8d3952b4e00b20c5c5d5135d04862a58937091a56d430584bb260a0034a1a40f180ae0dec8ae83688093062c0c88265009209841a3833b28fa1c24090889b0dfa03c433b86730ea2508ca954193815a45f20c5c0490e1215cc0c5858b0cee1bf43ac812d024207c402486fd0ea215cc0c5858b28fa1c244e3816509de00848648a910cf617848e8419180920f240c5c0490e1215cc37e851910fe13a403e820922f905ee20c8056809315dc44d817f0242226c0244177a73212344b5416ba5ce17ac3b941658dee2032061c0c3099a132c87441638752443c26a929482bb4a0c93a910909de133c00d4157a1c6030c26791fa82a3441493784cf24f9052e12a82f121910506a738ab6827712349e88532826b26f456e402d805a112c02b412f88aa36ea094c3eb00ad047e05c801a8227172c0898fa303fe3fca089c1fd040245b2076c0ed16ca2d843ca8b3881db03b45b18791166d03b63c6879b1675033e22483c300ad028e63f80f2812b0e647ea84511fb10206157805680eb0f5402b401d80ea0254a53801d0102069404a818b00eb020400e80cf014500760768081003a0484051401d803a01d40bb818a81db054403a801d02761e4407640a38146041607a801a810308ec03a405780ae2cbc0be814a80df05f404a40578296059402b8b4300de1e6c5a2406f81022bfc1c5814b0292015c5a183b30a9a50dc575815d04d227a431b831325ce0df4588405780ae01bc0a5808102e6055a078c56f072d039e32386630d1502be4f483310fad0206040805780ae2d1a040caaf0295015e3c88057168901be0bc814a80af004c3ca8b4280ab015439b87230251015602a92a10e564a4a02ac7290e824a72010c0130db9007e28c90be803315b42c640138ed602bc00f854d00ae015400986170e9a4e149e387770cfa063c010858a8027015419580570ed602bc00f8173286e51140bc8137026602c400984c5010203c400c816b055e4e6c03789d90152039c55c8ab7020a1a9414d84a509464f1ca2c915e820b2acc55d826d0afd039e07394e6815316dc5988aed16ae2afa037c06f01523f9c2108ebe81530a2c2158eb880df3af47fc81cd093500663b580af003e015c009808101e216440378709098a50dc0bc80b100aa04b40998137065605cca228721157a2c846e0819100323e1475e8ffd1ff2241c0e6877f1f724004306874b0dee02160c793c68033088443b88a100323e0c7c58f870b8617a430a4019844221e43e48019020a02a47f38ebf007a0212054c22110ee22841458feb1d72077c634847d0d023fa200ccf9905163e52009c76b015e007ca1b81790162015409681330656015c0b994450e42006c00c8abd1642) (ReplayFast.packedGroup 6 0x3a68248261040641643fb905081b74a6c99a859f260a036c82c821320a1036e10881e920a5034e08b95c4816f3ddc7bc825b1ef5024603e8ff91fe207c47f3407d80fa3f940ff8fee80fb083412d8fe280bf0e946688cb1016e0404051405d9462198c011405b854e03fa02ccfed1fea07c4800403f894200fc0c0806101aa0894438886f0f9e11b49c593c501d2023c04888af0216115c14782990d9e0e4c3f24033806608ec0bd8f1880673c7413391e6802b44f40b38ef3000a1c8400a81e90422099c89f91391b2e44da00ac005227a1c3c002913d2712059c779805f002a44fc00280d302ce3bcc89e8431226e00cc8a28bd1093e20dc98382268067005489f843508620014390801d006616743218319107900ce2e985ff17ca152c41e949506320ac454e4015800a1844a89400582ce3bcc00a9135000a078489f402f8dda0882002c1671de60014860805b227a00bc8a3932903a644e402c8221086221e489b87c90066532a02cd13d02ce3bcc017914703a644e400a9135273631e2017c015226a059c779913d03924484017821104ce44e489b95bd1b2d00be0b38ef3002a44d40e491210bfe44f4002802f086210d49ed8ea9226e00241798333228a174c34b80f308a63e749c68138805f059c02f8ef2802b059c779913d002a07a4133913f226e1754814800521824ca48a381671de644f400a81e9227e099c89b820b2272180411d80090cee365c33e9385228645048a28291002617c431385c70eda1a4c3bf8aa90795005600290c1026641ac06a81671de600bc1059139227a00542188435226e002419984a1228a087c3a7887110e6114422987cf11ca45047ce93c501d20a340a480b10ce23a54327914314ce0654119401582ce082c89c80052182005413c9328802b059c779813320d6082c89c8005218244f4110886f271652dc1628b02800b059c779805f02ce3bcc11b913f04ae44f489b8267086a002400284531f39001689e81671de6095c89b8267046e44fc01983210542087c43892e50f9e2f4413791450b924504300807d02ce3bcc019913d04ce2a2c6c294cb000a016402e90192242052c00a8d19262a41ac08c82ed04a24f0400e801b06b20a3406d817d0ee2088c1c242a1854244f2190d13d02ce3bcc12b913704ce1f1498382a1043d095e11b913f02ce3bcc89e825702ce3bcc11b913f0862017e02f913884af084443a9138846f059c779913d0c2247440f088c5226a451c27281d32271082e0b3805f1de5059e1938167086644e421f913f0bda082c89e823721820c8489a8747044221bc9a2825686430d1411bc32702ce10cc89c843f041601a419b4167864e059c11b84392a2508de0b39139046e44f42fb85fb228e448444a9388846f0c9c19a9139226e082c004913d025643043b08841260e08da12bc20b066a0024193826908ce119403590192286448412b930a854312841a84237866212841134167a26e082c193913d046e3e7415091390642059c1b2884082cf0cd4004913d0ec24304233816720310c8619a9137054244e4190800885430c9c21c913f227a04c409b906b054244d211bd137066a114c004420b846e0cd4262810900120c9c89e8325227210e4219913f226e0a84229906b1f3a0054860820b26510c96192913c866b0c9c89e8441086e10f489f9139226e04dc89a82a120d60d7489e8327088244fc09b91350e8e10f489b8437227217b4150906b024e4304110806906690d96983822086bb44f4266812721810c9e89e83272272083489f81f114b244da193d2f70c02183c89f9121039608de09b913481a7544c89e822d01a610e4192913881a744f4069914726521ccc1ae90c081a744f411680d31de6017c89c8431046e44da069d13d045a44fc39780d3228d09e641c91d081a7544c89e83272182133489c913f01a610cc89b8279066304c483540d3a27a43042669139098a034c8e8432782560d947794325899a0c9211bd13d04ce10d400485ff098a130c80c8451228219c411b405fa27a084489e832700be13341b290c080bf017c19b832706620d96462912103920d72198c331226e10ec00e83e906ae006a1aec12d22690d5e00f85e686a304948354345825a430219bd13d227e544c2f68221066b41b413443218642119c80c4327a27a0c9c8a34333893e2f4496d821e86630fa404183d3088a0cbe240801c864f1cac0e9432582564302190c5f30bf6450c1649120846f11a48a14235864208dc11c823521b908de808823720290c8686890e7047e404a0aec6f302ba487426a923282bb13341d54147828e057218cc4810b210c56579864116c10bee3ad875905f61a32182c17b1e5905b61b7836d156503d60838d9d1471027e0b6801d0ada006c18a80f5013d0aa6052864108c1058613880c5078d027e1548abb0a8e00742b6801b0ade2cec2b88ad30ebe04fc04f8b310ac21f74076943713fd027e00e856f01da00741548abb0a8e1b4ca1b8ae9014a0074a1b8ae9161e15b400d856f167615c4569839b0ebe04fc2ab85170d9e1f74955881f02c25454264809e82db0aa40b68b37003a15bc59d80b1286e1e3459c42a9803a15b4082416d803a15b400d831501eb004c59c801d0ae22b4c2b6801b02da041c58f80f5166222a40a482a9013a02c440c87dd25560c1448042a9803a))))) (q (q (q (ReplayFast.packedGroup 6 0x1f41578fdd1ff2336c7c38fe719ae3e643a2803e848b04642b68137130213ac296852b0a5213bc38595c502f20b542c5813102e62234975859d04461b642ec82811ac204bc19d8379045e39249618187062a19046f78adf063a017a120c37d02b107de5918b0d048a2caa0d2cc8705f5057e0c3815f061a0e220afc01d165a1e6c59581f70b22057c0b98ad0830f01bc5748af3034a01bc0c3801b15e600742a68ae90ada05cc2c58acb0f2a0a4457b4187830e01bc574418795e6061c0d2c79b15e9061e0c38ae515e60df400e854d0f2a1b4c57b8aed0a0e06945398ae70dca2b2a0c3caf3003a0c4c0bc818715ce1b9c13d950d0671061e5598af30f361e540c38af515ee0ee4576418d803a2abc41a834702fe2ba206cc0d9003905fe0bf801c830b017c0528233052220d41a38abb02ff1e5406cc36f017f1e4418e405f84660194058834705220cbc23b805f15922cec57b854714560a243f18b65109e1534230863725ce0cec19f825f04c61a0c0c6405f85220d1c1198065017602fc058832f00be03643408683031a06141f4812902fe006c29280d327d9061609b818527da01cc7eb8ff103963ed20c2c137030a4e549ff92f70ada16ac2cf87590b1204ac9cc816b01d906369cd9397008e05fc0c2c07d1fe105fe2358feb03fe401206cc3c513863f3a02fc34704660194197847704ca097402f8abb15d227fc2a382890fc62ce4427941906e5017e119806504ca09742b4817f00be1e443ca818c80bf0e6c3af8233068e0a4409f832f08ee151c51587dd0fc64aac40f8185109e4f6406c845d08c2090431b846d0faa0dcc0768687026e18742d98603058a017c086437380264f1c34385d317950dbea1b80131c790db60608afa869b12b4583434782fa08ca18ecac7014a2bd2148c15f155e08ca0afc01d02f205320acc54d0c750536037801d0ade04fc1978477063a195497e878300460cec1a3815f286e0db40ac890115762ce43f587ef0fe615a4060854706de1f7c3dd8579029a0a442378485013a006c1f487cd14e21c1c81084eb069204ac0628683010105661b6801d0ade0c7432a878300464bf419d815f286e1b840ac8373158e26ec1a68b2a86e70db400e856f063a1954011832f08ee0dcc8b987ef0f760a4400d80490f362ca21b9c363003a15bc3c186e1018228fa1b8c7ef0f760a462b280c105210db600e856f063a19543c1802325fa0cec037834702be50dc09f8159065e2ad457e8b090a8e15a43ae8371124628ac070809d0f9a40841b687eb103a12143cd8b0700924cfc00d848716010db60ac836c86e31f74955836d86e2558a0afc06f003a11dc1b5815f156a23ac57185472b0a0a243f18b09109e1534a0d436b92024efc4ff415f82be2acc55c863922e5063656380131589057e197847702be15a40609173145a1fbc57a87bb08de04a400d80490f362bca0afc01d065e11dc2a6850725ce02cc31b870d031a006c5738107025203040af434d86c228fa18ec06f003a15bc18e89c7004611dc1a6943713e62bf4583879b16110d3623b834d00c90c7623b801d063a01bc1b5834d00ca16244f9801d0ade4bf419d878308ee0cbc0ac8ae30ad20a241b68b0914e2141c059436b88ee0cbc00e8159286e0dac57e8b090ad20db41b8c0490f362c1a1b6c01b2ac604a44a4436b88ee27ca1a6c9f311d50c764f98ab4833b0cbca0193150c06175c0068623177a0c740ce42a38cfa0a8a115c37926ce08ac343834d0c2e066a0cec28126ce19f4301847f018a35bc63f884c81bb117c06e419b833606721b4c1292419055e36c92748187030c0ab436792722cea147c179003904be1b3828f025e08349204367a4a64a440ff927086cb483c91282671e550cde19b924e86bb1db459c435986ba0d621afcf2d2422080c90e435d86ba3cfc0f88f4c86bb0844133924486b3495c93a82031ec10d468ea91d703e2476a1a2c34524923cd4108923a868b0d14133820324c50d167a181f11ea1095e12b91f4866f3d5c133928a866b3b64133905a866326bc25a859f121e005c98243259eba08249384321a83a4bb49c392ca8633433477681bf21b50c2692a924304223cf2158c2b1061208341098f5c86133d240f4927085db15b49ed8c8d0bcd0ac67b29291042249e2154c2a71eba3cec12d8f64854f0a9c92981e924b50a9e130826725210a8614e8f491eba07c479d429d853a494c1089240853b099c10192708533094c11d9252825f0a3c92d4095873204bc04a417f86c20d7c559402980520456382811910fd00a689482990a3200a408a817f0a9a03b208ac11526190a6600e854b0a32046428b84ed0b120c6c22d8299005a13ac14e939b045d0a7618d87050cae0a0414e4033806647a48fe82531e3d0a7619d8a8c8533007408c82d4852304a4237428f84b607c493c42898a8e3104a0082a884f30ab4108811284af3c7c10191e884a308440f88f18846f0a7414481ff04b647d2119c32f09050896313854483f30d240fc4223895e550210fc30914ee133c26591008417231418041e18f8619dc12e41d384ce07a47f3414f929e079c0a74195889e10020a5ceb91d7607c475e41498e960cb2080c0ad011503a6074904920a207fc82c40e981d2411c12d905281d307c4106904a81b7036c0748267042207a482387f72095) (q (ReplayFast.packedGroup 6 0x1714098822305820e3c054806f05f20afc07e8025026200c42e280a9071e088c160812b00320be415f806f0c6e0a3c08881a5a25203b2018c025025600c40bcc71d06ad04460bc811110fa07dc5358aa482f32cdc55d82b3163d03f658c8b1b0f362c3a018c0250262088c16080a9034a0a1c044828502560e3c00c8c87006202ac32980fd0d3e39140bc83792a6505e60bc82a48063009405482850bba00c48948e45054900c6326828f071e01bc012813104460b0405481a50256006417c85dd057e0e1417482af0a3a0a1c14286370062264c4b4811d010e07b427882a485f3176497541a58eb617640d242c1891a0e62143c02502560ba414382ae850b00940958019004a04ac30583568447009417480470bb6082e18682ae804b009410582512a9d082e01280a905d2088c33f843104a2007c1cd84e905c6045c08c820b0029088e01280a904a2007c17c82e3027204641768efe804b02a4037802d0cfe094400f80251296188401982ed01ce0ed459880752079039e1b280e704a60c12073cf2704764842012c02d04a219c433f85d1071e05cc037828f01da009c3e580e7004a29c4975952b0446188a07ec1190e160062054c17300de0a3c1748137025a0e3c19b83ab015203f42e8867f06f600641ab92eb1b2e0a141a480ed004a54ac111c0b10582088c7e842c19c7a0c744ec879b06d50a161d680ec84473f247e18eb70e6e0cca07ec137025a0cdc1d5802d0bb6039406780a9071e04cc0b9806f051e0ba407e831b27b60a1405893dd0ca62e3c65685b50c5618b4111833d175a0f9ca8e826304ee321a142c2e906920de424983ad050a13b4a5a833d05810b861b58ad281fb04dc0968337075600b42ed80e501520e3c037828f05d20cb407e8349015602c41c2862d195a0b8400c40a9826e04b419b83ab071e04cc0b9806f051e0ba46ff837506460ca40b2862105be541ca2c93db005a346ca8e85db0b6a02c452783d1038211a41d7831d13b2050435780a8875f401476181d91f590cde09b833704a2553c0164337825a17448148018807f0cdc01f8f6104a6495a1d6c2e92aad0eae4ca93b687430ba4257426d87420eac102826c8757483c0f8921a87530ea4102817b23c90ea68f981f123cd0e8e116816324dd0e8690e922503de4842121d1f523fa07bc8f442078486492491e820724a1090e121926303fe4a12121c1ef048649ba06ecc27184a0c3c0148c06803b037400e436f86de00721cfd2e900390bb6176801c85b70b6c00e439dab8a00721abc3570039017602e801c81a7034c00e439b8bce007203bc07700390aee15d801c87334cfc00e4121824200721cbca410039007e00f801c8237046c00e43958952007200cc01900390e4e61c801c839b073400e438f8b2200721c4c8f9003908f611e801c804f009c00e4387922600721bed3c700390dee1ca801c86ef2abc00e43758e4a00721b9c98900390926124801c868f190c00e406580ca007219ed5b500390ce64cd801c862750dc00e430da6d2007217dc78900390bde99c801c85d315b400e42d58a96007215bc56f003905ce0b9801c855f162c00e42898b120072140c587003909f62a7801c84f7153400e426d82f6483212bc25723d2098478f425783d2096c78c42518a5e00720fdc60103f5091600e854b0f61090635a801c8467061c13681db814a2aea0ddc01d250203b20cfc7630eca03b2036c06d26ad02062238080832b095c0cf825123c900961d685f8802b009400a819518ed00960dd81db0049067e12b825104ce3c6a0cac1bd03aa3c120bec351037a09f20bcd429177a1a3a0acc32f0f51037624a85e6816747c47e191ef0efe20d2042d52b006501f60b3920903ae478201fc07d066d00a60428029090600fc08c89372b8a12649ff80b327362a8c47484a8810b0464446803f005208cc06e8137130213bc389817d2252225c04240dd82f200a42c4817d051e00fc4468119032a03740cf8159261219f48ae93c710fa0d620acd12902b24c143898a55287a03b20acc08105c6553c9e38158833f0ba46ea40dd8ada046409c819f0482179c04085290a560372120d39b13224c120cfc119225200a401f8897111a4c242778713010906560be9129007e22340cf80ec83133ffc0e98ec482f305f48948029007e225c44681790cfa4f1c0764179801a0f840be808107ee021604280ec82b321f4527402980de00742b680290b1502f611d820502f63cca03ec23b02f63cfa01fc01d111a04642b6803f00fa4e64a13870b0e264e6c982800d016604e407d80bd02b2314ca1d8efe81671234099807680fb00fc446811900fa0c6c9d6948d270a02cc2778189010102ce36c854d291a4eb42b6939b016613b452a849313424b9a059d305002e15343b180b30682065203ec03f111a046409c8179105a01f4040939b05fa1c4c0c7d3052a4a0adc77f407d80fa063c33e8356831f4e6c3fb860105fa549438582410b3901f62b6807d27361fdc17e952525d2167203ec5d309de13ac385859d0a3205aa01fc56d111a046416a858b026e260427795c50e16091401f8bff0cfa05aa01fc245023204dc4c084ef0e261c2cae281790ada0b542c5813102e62234262845b0482063c0ac94370db604bc19e833b0162178417b8e49258600fc1b789d91bde06140c3403f816e) (ReplayFast.packedGroup 6 0x484487b909d01aa00ac01d842f0052002491e802f00d2495408685f326fe21041344009825600ec2178029001210e421b82c905ae0094344403b8256000409b9211005604c484e90f701aa01bc26291b100ce04343ec87fd164a1c7487b806709de0e6c91e85ff0a52124c2fd81c3035a06f48f4823122be09dc33c85d703f100ae87b82c5059610bc8d84009800204dc9088009086e00a4aa393db22be06f48d84009805e04ac00090f72092018409b921102620a3c01292490012495492980731c66427487b8e2f098a01040589027011649442df85e90076496426f80df00563aa49ed82f305de0474107883a80771cc404a8bd8805f000409b921100de00bc020803b00da409c9288089054902563ec808f914209ca044c743039646c49ed8c0f23d20454111406d82560d5a01dc041000204dc908803b2362072c0e192510d0647a201dc071065e022a017c001001249241978001025604dc90880290cee10bc592402b839646c2004c477004a032a000c12b026e04c40b984c50206000401493db001200bc84790eb234200ac16893ff243100ae03395472292060406a8073011601047ea802b115e1f543ec846d0ffa023c8208e7f241608c40369216805f002408180730002022c020802b00524f6caa38131025605cc262802f007644948628fa10306019c06a82cb021a1f543ec846d0ffa023c80e8e7f241608c48b2806d8bea06b201dc0010052040c00493db03ae06f438e91b2805f41bc0de907c8013040c000802927b6551c098825b001200bc01d9083037a41da01dc001020604c40148009005e0b0409b806f098a128401d93ff0eb100ee06e83170616304a017c71d02050026081871d0002096c0bd810300524f6c09882c1025604dc91391a91c2a385c84a90f1051200c425084010eb248dc39582d118250006081812b026e04c42628439011210dc01280010012059c8488451212d00260008103086e009421c813702e60024820806d012900260008137020610e49098437004a48542df8131211e04ac87580d5098a01843a08221005e21dc16288a127b609cc2f791a08003040c21b8025028a10e40958131051e05cc2628009044e000487c80d5007646cc16580670e8a00ba01dc4c5026204ac0818439086e0094004822702e60a3c0a2800121f203541f9807306020b1408e8087011a025c8258c9d00c21f54017873f24ba247c8b08181007611b204bc43708720b2401ac2d70d1100061f98073098a1d1c110887110de1f3c9c581d7006a458c87d80d5039646d4180891f058a497c45782970946000407540358b7e13143a3822103ae21dc450886f271609cc0ee81cb0b2e17a412a912521aa46dc8c880d5049e40c4030810b0176025c01a8fb3042e02c212ac073098a0c041628255193a43f446c90e084ab095481c82c923dd095616b8c0f2099089e84f90a10e8e16fc0e5822120fa21dc450827303ba17a48448c0f214500260818437004a0514044843907e601cc098812b02e613140b382270e8e170c110887125ca072c0eb8255051609bc22889750012247c83f428b898a1d1c0e5800100061144832907f005e0b141804255898a088443892e50b8642b4842907920ce114c180891f1f120b1485d806d093e40341378061000600ba113c4c5025610e40448437004a059c09890ab08a242e20b3c4a1051600f4113887125ca1f3c13785bd0b9e172488c82552309040e081816704eb0cbc2214255a78a0a340d141e58946127c84741678256040c1cd851905d21104157410382560e6c24985290a3213bc09882c1026e0a3c0b9806f05d200a421782550bfe0abc341867701ee4b0c12e81030c3a07e499e952b02ce0d440de827482070e6c28c82e909de0abc2ff893d0c460a442e9899715ae2e94ab095d081fb040c0f280fc8207040c102817b247d040e081924a84ab04c4159812b005210bc1608137051e131407b82f904aa08347f391b3242643e401a818300ce035416581bd021a45843ea82ab08da023c07442f983e2128412d9105243e46ec1658b2284ab095491f42df801e005c04542b3856607c412d90a68567427c1069098854b0ba41574287a42208349064285841a095690681cb235d088e1da8b36806314a4018404b969a012c5b141f7819a04d405b417f814a05fc55d416d82da1d149f5416d9ff21d0c7ed415b80ea09547f2410383e2499207ec207041a096c91d40859e7607148da403f815e1804311803f026e04c49cf403f805200fc4c98085025a0062042d39f024a006201fc5d30baa00fc01480af27b6175c30082e906ee05cc04280e72b161ce497e8135058619e4081408585d20abc28f83770bae174c2ea8025026654d45d692fd0cf211cc04240af81fa02bc9cf812d06ad02be07e8251004a0ba41c780af055e007c1ab851b09d204b42ce85af1402238a057c0fd015e09440ad816d0bfe188a0b6c2e902d9056e1c782e90c3224f4096812b088a056c0b6c01f09d1056e2ce82e3057d03f60928356815f04641ab40a9958a129c55d403185d24ffc0ad4025815201bc31b828f05d20e3c012812b006219fc157801906ae14d430580fd0092252c16f875b0d4a02bc0b6876f11a607dc3de8e9513fe1e4441a41f7957604463c88ac8815f09945638b3916562bd418580ae81fb00c4012812b0032))) (q (ReplayFast.packedGroup 6 0x24a01cc085007249c40c590b325363fec0318721204245748c0837300361354888812d245a0a4c14780930d0608a201cc0870422021404a805300c645741b9801b099e441c01c8ba7237a04b40e49220812b021c108808500c645741b9801b099e441c8b681bf03aa46f489d9220810f021c04282b1054217547ae8f4922ba40a403183730996006a049ce3d0e4e0502043c08505623cc403782a125363b0481086831e023c8c11483b503fa2ba2042c08507a6021c154408b8cf2002c0fc8276810f1fdc04283d3011609f414480ad019605ec043408ba736021404584770cee1a0c0f08075012618041618085066a569c9cd848d09be2c040318027238e2d44133877f1ed5024e042809500ea18043fb80172b4e0ba443a83d307d200e427685330dc2113c04981cd0e921c1425c8b2316022d441c8865f0ace504204acc9f04ce39f2049c5a10c45022e15295a681130bec973408784ce3d52042c0870126022401c939b0116496c14c924d0d0602148f6408b925e0ba4045811b001e003498287e90b3e0f7c257839481273a2c71d85d5092102260438f3b1eca1754300821d07c5021e04380891e75023e2ef8c6d07c6003c006892f0fd20e82046c60b283a022c982800d02350226308902127361ada043c089010d022e1989166811307a481081d92301021e30882a680c301847a7820d1ed1018610881e924f900f601e830903e20182017cf63252a084c93b4009805e0022039c25723d647fc1338f2080e30a0c03884cb099a43fa038c3dd21e901b67998f3709963d02035d15d07be14941f0859f043a033a034c0fd040d019e1d4824280630d1405e834500623cdc0f78f4480c3080c7af403da4e60c241338f4a806b17fc341801f0482006c01a803d251a087c936821102563d6201ec0350bfe1a0c00f8241003600f40949276807b00d42ff817b040a08ec9238a591e9d00ee1388134806b17fc341801f048217f401386170c0600d409b812b05fa047a01ac5ff0d06007c120801b0bfa009c30b8603006a08b4265803b27723d2a01dc23b277249a201ac01b006a00ec12c926280771354104910b237e04b40e49224806b04a47a24031868a0824129923c805f00bc91581f1242500be1f481ff050d0026004921e805746ec11f927a803b0e94087822f01fd002e05582e712690026906825b24390006000813105b604ac0008003087a0d5a001c04700e610cc0454001825604dc0b98001001200ac005803b003a000c0ff802f059648ac33b92c3245e11ac821402fa1de443c34181c321c9000e00e813702560004001800b007600bc0158035059635b46b58031220500d600e813702560004001800b007600bc0158e131c2200c490e401d8076002c0158009000204ac09b8131098a10dc220801d010e023401a91030596487201ac18300d617ec134883f007a0b2c01a403da12643bc01e80d508d900ee0158003001200040958137098a43648d3803b086e11048dc91c30bda01a42e1874304d2210c047403b8002000c0058137234e04ac86c82cf2392371c6e2802b00120a3c01891b903fe470c33e80f7238a11647dc4031851200c2005c02b00060024000812b026e04c40b984c50016420486c91a701aa00ec0148071238607fc8dc954703ae44aa01dc437088246e48e185ed00d200ea005c02b000204ac09b800b21de0184220803480c300ac000812b001604dc877800302e600a403880358396443a018c0310801002e0c1802b000600240008131058204dc0b9806f098a019c036802900c2002c03892c3006a02ec56840718d0619dc961825d20762bea030d09300c21a0c37f83b5211901b6033818300560024000812b026e04c4262843708820074043808d0016424c030c1cb2161002e01e800a805704ac0158179009f0094342402faae60b2c1669116805700ac0128001051e52f4065402b804a000c0048137051e05cc03782e9005619e4157851b049e013c13b8983042e00ba027c7b504e202c201ad04303964162017c96d08a2292a015c12b005e0b7a001c12b085e00a40018c0f005600be012835708721a3a015c12b085e0cbc0144003826204ac217811d0052021c0468145058a00240008137098a000c85a922f222600bc21b84ef24e61834034802a805f00949448451252d000e095842f0052000c21c8a11025610bc0148003086e0064098812b085e04740148087000610dc012804f0c1e10e416081370e1602ac01787630086068436c85e4805f04ac21782ef000600a421b8025026204740438ea9074a10e40a2828f05d200d401780078a360aba001c12b085e04c408e8029010e05141628071001200041608137051e01bc26284ef073656843708e490c1a0bcc177870b090a14a4295802f000e000c90e909300d217cc06a803ba71e09a2017c1ed0f6a097c10780b0800f07b4049824b1f2e439411990c313b621f436c9114800707b404680710006018403490510126092c7f791f50466430c4ed887d02ad000e162802b214a17cc134883f10824b943fa937f021a001c00180d7005e41d42e7826f0a7e00ec85b84ab182a216c2ec8695044a42ca01dd0750d4a0a5415f819703ea02c40a08f84805f2a6c13a402b807a035408687d526fe1f3c236884108e2165c0c0826922d2247c93a4009800204ac09b8131098a) (q (ReplayFast.packedGroup 6 0x134249806306b21db40b980f10cee00a417483b516c21cdc1af8133025a13bc2ff87172a7e0a4497e8bad00fd013603183590eda01bc078839b024a04b459c83b506be1cdc0f28c54808700fc33e800b00de05cc021839f01da01261488862808700fc0378019051e4c2443a8025001600a4024403f804a002c00c8029051e010c00080310fee21d4037803f009354941968138808700040164025858203ec16a848d0972002c00c802905d200940bb8a9d0d2e17fc0e38716804b0b5424684b90582002c00c802905d2010c01280010ec6071c05d8533024a261ca44404385820e740938080804b0b0407d800b05aa123425c8869003200a417492f7260a02ec00b81170c9208549b88021921e1002005c01900160b54393848d0002009401082c112f6020407c939b048a3bfa012c01305d218740bb8a9d0729008600c800b004a40841748021260a1c0447b9398804b12340068077063e0f8a010c00b00020064014839d0492034c096857c80170a3c0098049003200a4005852522ba408463683e107be553c3ad806f001a167c03182b506060ca40288173070201345a78ac716562c6c01986ef10ad002e00c800b00020204010812d09cd008600c800b000202049cd82e9051e059401087590eb604e4380818e804305cc0378019001600040408025051e004c02480290652010c3a880212a0e167c2f0806305864c14056805b04ca1a1c114806500ea02fc41a405b81024e6c23b807300b609c403a838100661e443208af680eb2ce43208ae880b7069c02d8ad3167612b457e405b80661e4449f81c080870ca4012828902e601bc00c800b000202049cd80bb051e00a4380874b12364c1400b80ad00b61684227840106960d0c1aa80430d4e098c3e685e52a56007202dc701260a003400b84df2736004c02482e901ca1a440d18401292e0144a4283810d0e018c1328033009b1db45274033969e2b1c2458b1a80170004019874d004a19f400c868300de19dc30e861705d20a3c0098049025a01340b29489001607e4058952b016500ce01280190d0601bc0098049005200cc0268f272422084490693db01a1013603a8b31169e1e445a84033803200a4012868300de013c75081730cee19f430e8617051e00cc3aa805b009a4f441da800b03f20b8202dd3db10ea04e4830801480670094144861d0c2e0064014868300de013c75080ab01de05cc33b867d051e01243a480330a5214c431982ed01524c2443a81fb001a04e41d8805b002902a6012867d0032018c0378013009a0d641da835c806702ac174800b03f2224ca9584df0329009600c804900520ba40378025003e0abc0b980010a3600b401886170c3a0fa405480e7009e3a84045800b00661a2c0d383b52a7219544908b3b0ad609643709410815304b417a404f91de2c7c1838b0e809b0ba4a79861d0032007407880078c2e1a0c003808a803b0064012954f0cfa1a04039401980de0cbc128838f0032012400e8b4d16621e6c5a7401d80320124037832f071e05cc8948863051e02a409f8377003e033417481b9003a2ce458f8afd120215a406087eb0fe615e43ef81a91d9e127481a401d80320124037832f003a04b41c781732252218c147802500020eac1d6804d04ca02a41bb8303125a0d841db8825255626e43cd8902809b0cbc347868b0c3e26aa00cc06f065e0074128838f00320c8c0764019803a04b4181800102e60cbc1c78025051e0ba4037804d065218840ac844b02ca007c342801905c6099417686550dc20524028804f01a901465988b3906a62c3a027c381009e0444563404f86c20edc41288272556235c3ef8a2b11e626cc0a18834809b0cbc057401d865e0074000804d088a0fd40288a930c3e1884012806f01fa0a9428d80ff11da034422880e3009e46ac0e28f3081ff0ddc33c8277197a1f2a07ec32f003a1884057c38f00a701bc0764051865e01bc00e8621071e0692027c04f062e0c2c594404f966e0c3c58f404d803a187c197806f0c4209440008025051e10c41f382e3015e0034026845f02322a4c1c786d912ee570443e896311de11547f0401d80020cbc17480cf005a007409c811909c201440278053191a3bfa028c32f019e1384016838f05d2177c2f183db26220afc43e8c8d149d013e174832f041500761978001005a013c00f801c809f1734988401d824a0ba42768001065e00b41288051276e0f9c2d080fd22520074027866f049a0cbc012868e809f0cbc027401da2520094147801d104103f6000832f005a0944171899306ee21b477f40eb82e23af206fc9d900c903762478697072d026e023852526ba0f8c364809a81af251c77c40d59ace2b7a065c24704e2098c1c28c82817b3bac772825b1dd902ee05d80bd1cee099c71a40bd83d2098471740bb9932325412d8c88812f3bb47b48f2f05d61c6204acac50dc62b22049c2bd057e0de499e408584f62ffa031c03900c602141048211250d021603180850072499c11d8324810f08a4089818680c700e40428f491eaa08141924039810a0ac404282a1010a021c01c929b20421a0c13c8229030d00e694d8087010a00e47f982111ff500e601c874901264a640c590b30e9a48b414b872100c5024e01c818b010e02143a4874d0e420844854922124fe0a5c031c28f25361a0c810915d0452) (ReplayFast.packedGroup 6 0x1d6ca0e8081204220b409c88c51dfd007600380010026006c19583290646007404088b307f60e1c1fc9387001a167c0d18173006200ac0838e2a8063550c05e81e9063100ae58f8b2b0f222cb200ec32306520cac003800100364084497801d0ea200c41f1859f0e3e0ddc0d9802a80631d44810800d02d200ae015802d87fe035a015d543041a1334108812d1dd9007649790210292177c1f1817314a205440a9801d042608340d7401d82a200740ec8f44803b01840f484cf1dcd001e09b875b000e011ca1a401783b62ba2003c00300024e540b9806f05021d6400d810501ee4b0c0748017003a1a040978091000e0584724802d01d22b3422c812906fe0a14015402d802626ec148893f0f222a9a003c01304ee51dc03a80d5000e017a00ec003000204149ca806f02e6005c96180e901ee1c840958281263e1d6c3ac82370d0e176400e952b2ac251dc0c28ae900be036441a401d8002004c00d8349054608f4306814f2a7226ec49f836d0f22041c11a8afc802f4b0c07480f7263e1d6c3ac86730cf6181411b8017035608a4062834f008a066c9914017aa5655840328007830a0632001c0010006007404d8137000e01a417f8758800f000c0b9801d258604dc04d8001253e09b430e8131025601bc00d8017000e16c412c821f0e920b1c4f18093009d001e33f861d0c2e022c2918006802f000c00e81370136000494f826d0c3a185c098801700ce073c0848a97267a0de416e80ab069207aa014c79115e90076001801d000201bcad3803102e6007c082806b26ba062c81083930e4e0e5ca8e85270d761d3c3a4825908be29444bb80218c3a185c23f80131ade0bc40ba89430196097a00ec0010042033a001c001000604dc00e95a7004324bc016401d800604dc01880cf003a0adc15782d522b900760018137019e00c4000801b22ba096400e400384b200e40108d970006000445983fb07f24e1c006859f02720f9407d84b1048a25b2010c001003600e40b980210052033a010c00126ba0554007800d08be17fc30185fd006a29440138b59018e008413f40398002006c0c88069006204ac098821f0bfe188c2e98085273e12fc43e82b8805304c400f82ba802f005c0208001020a0402010c93f026a08b4ad5401d826604b410f80dd079d006630182d2802f005c0188383019d005e0008105015a0fea005c1c12a8608b409a4001851e005c00c802100020ddc00e806f07c20034aa7915d0a4a54ac13b80f122fa1a1a000c01700320084636915d000200a41ef800b13260152012c2ad030d0086037803f04a205cc005818700420ddc0e3814d159a2b7c569816f15610086037800b033e00fc0c3802102fe20d2010c019007e02c4128848d0002005c005802905d201940108039273205dc096816c80030064014800b002e010c0b98251007e2b740588e3d00ca0a4401080010049010e810852522ba31b41f083df2a9e018c006859f06fa0c5448e887d056a293a01fc2d504a2123400b80192042002c01482e903c600fc1cb8395024a167c2759399042a4c1404680ad06821f3201fc2e9091a0b540f18251204220b42ef8077266a003c3e6834106860f04047813b06b60482000c017003220b4246800b00520ba40008039042a04b40d040018032005c000902105d200fa012c017003220b4000848d2042002c01482e90d3a009401c803fa732086c0bb812d27363bfa01cc82d00ee003c16a94b50b52182c2ff844f095e256c664820d19b1009600b800b038e0b9450a402180de123416a80170032002c01482e9072e0e549fc818b024a168c2cf868727321c5c1bb8276803b553c318902103be0e9c97f867b00d5005e005801905d2009401f84770086005c3b1827b06260a3c0b980b10002020405d939b00420074132803906de07dc032825d0d0e01e404c86370a6612140258adc8073008400b8019051e0c4c058806f004a002c014818700722aec59880a502b5007600c8043002e0004040939b007e09ec0378313004a002c00e80730ee64b9c1cf867b291a0cec19f82c304c609da01cc79502be2b22010c017000209ec0b9828f00de0c4c01f802506ee0a44a9b80df003a022200bc043002e00040404017802e00940058039051e54ec01f8019260a045c056806f02e603b413286d906ee0eb41489537129a1b5200bc00b004a00e4a9d8043007e00640008289010202ec03993050cf6005c08b80490eca0eb450a80210da9012600580528073000400c8043007e00e4039800b00de19ec05d8081005205cc144805125de182c2009305002e113c2d880490e2d00e600c80430002020405d803f001600a402680390512016c977860b08024c1400b948480b7000400c803f009a00e4339806f0016014601380ec809b099400c80430002020431b804d0c6e0994021800101020064028828f03261a1a028c05104ca000402180190312010c00c80b70c6e02049cd803f051e05cc343876d00ca053c4dd40518c6e099400c80430002020405d803f00160274147806f05121a1c353917d002e45d420080551c7a03140dd404da4161a1a021c001007e19f4012800b05d2010c144804d17fe1dcc0b586990d2e13a2026c043004a002c174804d0ba6167426e86d4809b00fc0378019008619f403183590eda2ce400c800b004a00fc33e86830086)))) (q (q (ReplayFast.packedGroup 5 0x1c30e8617002605cc037800305020004ad386830cee19f40829477004600a412e8161002e04ac09b8e45074a028a00bc14b106a02fc00b4029a586547403181950296080401688350052005a016c22920462ef2015c17300de00240008003000e569c34186770cfa041423b802b004600b4961951d032a052c01b8233033227f2016c00300020414003867d0cee1a0c23b95a7001205cc015802306ee09740b086031c7a188c0a585d70ba602140f9812b026204dc0a384bf057e21f2015cb0715ba0dc44dc40098002000c00395a70d0619dc0828083007a065400480ad00de05cc9ab80db004f08e405883130d0619dc33e8023159a2c2457e82910f220d9a011d4e10162079c0cc8ac112c9007633b80b505220bdc56940098006001c34180012b4e020c0ca86770cfa0a04037817300120ddc14892fd018a54da004c06f0106000c00386830002569c0ca867d053a002441e835906fa1db407681b116721d3439384bf076a04a43bc81d12295002603780030106001c34180012b4e065433b803d0cfa0a74004845900e204b400e877f24b20844923401d96760ed41b440098012004c02c877f16762d941da876d02523f5c3a7835880132d8c094877f1fe9001e0008003020a11dc003800911664e5449783fb283a0e1c9c389c1015a002c0378173003a008c56e80ed16c60d341b7832103a6047c800402381d60dbc076401d845a2704a0e88b302c64a5482c86e70dc62cb4190893e8017000400d40098002006c0058007000204140b9801d00de04dc0048023166e0ed411b80f725860244074803b1c79008e11681290e8649ba00ec01d0016001c000804720420f8c2ef81f3025604c409b805502a6051c15f815d052a2c6200ec1730016020c00380010006041423b83770522033400e826500460f4c02389090a4a40841f186870b3e16842ef80df026e118c114809d004e37bc56e4027826a2ac44dd822d246220643f188470e86015a011c01d02e6000c148800b00de04dc00483b515a500760b9801d000e000c11b867b056e008c0378291001604dc5d28008803b000c14882b702e6002c0038001008e40841f185df025604c409b801d0cf60b64013401d857e2914193807d036a0a6c5d0400b82e6020481080070002041400d801d0056002c0378339012a04a41de83a315ba2cdc1c6956f030e0c4c076400b81720adc1bb80cd1916002a015c061005d0076000800300360204810800700560ddc066801c80571b84040902103e626bc1ef80dd0e2a18340169543146608342668211012d007615b83770522002c56e92b7036e08b433d9576800f0004003801d0eb2) (q (ReplayFast.packedGroup 4 0x414001806f1576027c09e8007167605cc1bd8ad3166215942438a3715a60ddc4804007800601bc04f8001020a2aec19780070c4205cc1bd8b31014e121c2b1813d150e01ea003c78d166d0016001806f065e0e2404f80130626061c1a38001020a001436984db000e1e544638b1c800f231c58c4005800601bc1978389013e155c0098313030e0d1c0008105000a02c400387951069001e00387951591001e09e854718821f743ca8b5109f2334c2b0400580260dbc5628b63169a28ac09e875f0e59000e000801b0006001c002935d001e45740b9800d01921a0c33e954b20424a6c114801114b2062c2ea80012b4e041400b8859001201bc00c812311520c8c00a88c50041006609c874d01850026341867700de00640048a252a55005e0948086801322a4a9583a501e50016002822d0e42000400180070d0619f4082800900de005a004c27b06260e7c05895150011005e390867701da02d41488861003900261148024800b00240008003000e569c3418677020a01bc0b9802b002e033400280f7007a06540138ed11daa07c47694005800600240158017000e185c00095a70d0619dc33e8005045206740118063032a052c22c806d0e9a40f2011c0c5045204c409b8a9704560de416e400580de54ac0ca81372b7e4cf40be8004802f) (ReplayFast.packedGroup 3 0x4c7c352814315ee20d4aaa400f8aca333465b800f06ee1e6c4dc400f86ee18a41b6400d82e600040828003065e01bc5708ab1056e0ddc1bd8acd2a722b5c1c5879b09162b745678621047a169c69a400982e6001c1b1800500de4aac412800915c20ddc5668863147218a456840098aca04fc95588250fe6001c1b1875d00020414001800d1592354c004400d80060cbc00f875d000e0d8c1c687eb027e086495588250fbe00140378c4112460384006800916a22bdc16a84bd01da1a9435d88b502862c740508b0a80130adc1bb837b160200245218629169900362b2813f0fe6121c2bc4009960228e459140078002))) (q (ReplayFast.packedGroup 2 0x2416a88b51636231c188899f15ea2cac19188a90eb2050c3709333161100260028007169e121c001806f167200040828ac70f2a2d84310875f02e62b7c2b2832f001232dc0538b2a801304f463e4007800e1e440048173000e0014000810500060cbc037800d196e003c5648b2d136603b431083232622) (q (ReplayFast.packedGroup 1 0xadc1bb837b161209ac07a80331656170402e831b16c2187c14f80cd1bdd0026003800502e62b7c001806f167200040828ac7065e1e545b08621003e) (ReplayFast.packedGroup 0 0x2c0028001020a000c0378007158e2ce41b0817315be15941c6800916ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38242 : (runProg 6 (evenMask 217) (s38242,get4 s38242 0) p38242).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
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
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [12] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [60] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6499 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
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
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h20 h38 h39 h64 h72 h76 h80 h102 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have u37 := (R u45 (R u39 (R u38 Z1873 38) 39) 45)
  have good : Claims4 f s38242 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3528,(R Z7020 u108 108),(R u1 Z3 1)⟩,⟨Z1111,Z4471,(R Z7668 u108 108),Z1111⟩,⟨(R Z1817 u103 103),Z5644,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2604 113),Z6488,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z139,Z3738,(R Z7220 u108 108),Z139⟩,⟨(R u93 Z1281 93),Z4686,Z7789,(R u93 Z1281 93)⟩,⟨(R u120 Z2073 120),Z5982,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 Z2882 120),(R Z6640 u108 108),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨Z512,(R (R Z3999 u8 8) u72 72),Z7362,Z512⟩,⟨Z1412,(R (R Z4819 u8 8) u72 72),Z1412,Z1412⟩,⟨Z2253,Z6130,Z2253,Z2253⟩,⟨Z3033,Z6801,Z3033,Z3033⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4250,(R Z7547 u108 108),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1535 93),Z5150,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2446,Z6350,Z2446,Z2446⟩,⟨Z3237,Z6905,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3596,Z7087,(R u65 Z29 65)⟩,⟨Z1140,Z4514,Z7700,Z1140⟩,⟨Z1833,Z5712,Z1833,Z1833⟩,⟨(R u120 Z2671 120),Z6524,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R u38 Z256 38),Z3799,Z7252,(R u38 Z256 38)⟩,⟨Z1330,Z4724,Z7840,Z1330⟩,⟨Z2151,Z6014,Z2151,Z2151⟩,⟨(R u113 Z2939 113),Z6682,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z557,(R (R Z4025 u8 8) u72 72),Z7489,Z557⟩,⟨Z1446,(R (R Z4839 u8 8) u72 72),Z1446,Z1446⟩,⟨(R u109 Z2318 109),Z6164,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3052,Z6823,Z3052,Z3052⟩⟩,⟨⟨(R Z932 u84 84),Z4351,Z7578,(R Z932 u84 84)⟩,⟨(R u93 Z1582 93),Z5244,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2507 113),Z6382,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u64 (R Z3285 u56 56) 64),Z6949,(R u64 (R Z3285 u56 56) 64),(R u64 (R Z3285 u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3647,Z7118,(R u65 Z62 65)⟩,⟨Z1169,Z4550,Z7736,Z1169⟩,⟨Z1863,Z5774,Z1863,Z1863⟩,⟨(R u38 Z2754 38),Z6558,(R u38 Z2754 38),(R u38 Z2754 38)⟩⟩,⟨⟨(R u39 Z320 39),Z3855,Z7308,(R u39 Z320 39)⟩,⟨Z1358,(R (R Z4762 u8 8) u72 72),Z1358,Z1358⟩,⟨Z2187,Z6058,Z2187,Z2187⟩,⟨Z2979,Z6726,Z2979,Z2979⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4047 u8 8) u72 72),Z7507,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1487 93),(R (R Z4863 u8 8) u72 72),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2335 45),(R Z6206 u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 Z3069 64),Z6846,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u20 Z993 20),Z4396,Z7606,(R u20 Z993 20)⟩,⟨(R u80 Z1649 80),Z5302,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2524 49),Z6418,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3351,Z6971,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3712,Z7165,(R u1 Z99 1)⟩,⟨Z1199,Z4654,Z7761,Z1199⟩,⟨(R u38 (R Z1948 u37 37) 38),Z5866,(R u38 (R Z1948 u37 37) 38),(R u38 (R Z1948 u37 37) 38)⟩,⟨(R Z2809 u56 56),(R Z6604 u108 108),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z459,Z3886,Z7333,Z459⟩,⟨Z1390,(R (R Z4783 u8 8) u72 72),Z1390,Z1390⟩,⟨Z2230,Z6084,Z2230,Z2230⟩,⟨Z2999,(R Z6757 u108 108),Z2999,Z2999⟩⟩,⟨⟨(R Z747 u16 16),Z4203,Z7525,(R Z747 u16 16)⟩,⟨(R u29 Z1503 29),(R (R Z4901 u8 8) u72 72),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6254,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6866 u108 108),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u20 Z1009 20),Z4427,Z7640,(R u20 Z1009 20)⟩,⟨(R Z1760 u102 102),Z5541,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2557 113),Z6456,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3454,Z6989,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3542,Z7029,(R u1 Z16 1)⟩,⟨Z1119,Z4492,Z7675,Z1119⟩,⟨Z1821,Z5658,Z1821,Z1821⟩,⟨(R u113 Z2614 113),Z6499,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3759,Z7228,(R u76 Z182 76)⟩,⟨(R u93 Z1293 93),Z4692,(R Z7799 u108 108),(R u93 Z1293 93)⟩,⟨(R u45 Z2095 45),Z5990,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u120 Z2889 120),Z6654,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4003 u8 8) u72 72),Z7367,(R Z533 u12 12)⟩,⟨Z1417,(R (R Z4824 u8 8) u72 72),Z1417,Z1417⟩,⟨(R Z2264 u12 12),Z6140,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3038,Z6808,Z3038,Z3038⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4316,Z7555,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1554 29),Z5208,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u80 Z2476 80),Z6357,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R Z3261 u128 128),Z6912,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3616,Z7092,(R u65 Z34 65)⟩,⟨Z1144,Z4530,Z7707,Z1144⟩,⟨Z1837,Z5736,Z1837,Z1837⟩,⟨(R u113 Z2708 113),Z6536,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z290,Z3820,Z7260,Z290⟩,⟨Z1342,Z4729,Z1342,Z1342⟩,⟨Z2158,Z6022,Z2158,Z2158⟩,⟨Z2958,Z6694,Z2958,Z2958⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4029 u8 8) u72 72),Z7493,(R u76 Z594 76)⟩,⟨(R u76 Z1455 76),(R (R Z4846 u8 8) u72 72),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2322 109),Z6182,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 Z3057 64),Z6830,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u20 Z941 20),Z4362,Z7582,(R u20 Z941 20)⟩,⟨(R u93 Z1592 93),Z5251,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2511 113),Z6390,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3319,Z6953,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3671,(R Z7130 u108 108),(R u65 Z66 65)⟩,⟨Z1179,Z4564,(R Z7741 u108 108),Z1179⟩,⟨(R Z1869 u108 108),Z5786,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2769,Z6570,Z2769,Z2769⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3866,Z7312,(R (R Z348 u72 72) u103 103)⟩,⟨Z1366,(R (R Z4767 u8 8) u72 72),Z1366,Z1366⟩,⟨Z2193,Z6066,Z2193,Z2193⟩,⟨Z2986,Z6732,Z2986,Z2986⟩⟩,⟨⟨Z671,Z4142,Z7512,Z671⟩,⟨(R u93 Z1491 93),(R (R Z4883 u8 8) u72 72),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2339 45),Z6214,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3080,Z6851,Z3080,Z3080⟩⟩,⟨⟨(R u20 Z997 20),Z4410,(R Z7616 u108 108),(R u20 Z997 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5436,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2528 49),Z6426,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3359,(R Z6975 u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3719,Z7202,(R u1 Z103 1)⟩,⟨Z1203,Z4663,Z7772,Z1203⟩,⟨(R u39 Z1987 39),Z5954,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u120 Z2820 120),Z6612,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z3979 u8 8) u72 72),Z7341,(R Z481 u12 12)⟩,⟨Z1395,(R (R Z4802 u8 8) u72 72),Z1395,Z1395⟩,⟨(R Z2236 u108 108),Z6094,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3018,Z6771,Z3018,Z3018⟩⟩,⟨⟨(R u80 Z759 80),Z4215,(R Z7532 u108 108),(R u80 Z759 80)⟩,⟨(R u29 Z1507 29),Z5096,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6264,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6872,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u93 Z1076 93),Z4444,(R Z7645 u108 108),(R u93 Z1076 93)⟩,⟨Z1765,Z5575,Z1765,Z1765⟩,⟨(R u49 Z2576 49),Z6464,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3460,Z6996,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,Z7055,(R u65 Z21 65)⟩,⟨Z1127,Z4502,(R Z7690 u108 108),Z1127⟩,⟨Z1825,Z5669,Z1825,Z1825⟩,⟨Z2628,(R Z6506 u108 108),Z2628,Z2628⟩⟩,⟨⟨(R u1 Z206 1),Z3764,Z7240,(R u1 Z206 1)⟩,⟨Z1316,Z4702,(R Z7818 u108 108),Z1316⟩,⟨(R u109 Z2116 109),Z5998,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2893,Z6662,Z2893,Z2893⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4007 u8 8) u72 72),(R Z7378 u108 108),(R u76 Z542 76)⟩,⟨(R u20 Z1424 20),(R (R Z4828 u8 8) u72 72),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R Z2268 u12 12),Z6146,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3044,Z6812,Z3044,Z3044⟩⟩,⟨⟨Z883,Z4322,Z7568,Z883⟩,⟨(R u29 Z1564 29),Z5220,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2492 49),Z6366,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u64 Z3268 64),Z6920,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3632,Z7097,(R u1 Z38 1)⟩,⟨Z1148,Z4535,(R Z7715 u108 108),Z1148⟩,⟨Z1847,Z5746,Z1847,Z1847⟩,⟨(R u113 Z2720 113),(R Z6543 u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3830,(R Z7272 u108 108),(R (R Z297 u72 72) u102 102)⟩,⟨Z1349,(R (R Z4751 u8 8) u72 72),Z1349,Z1349⟩,⟨Z2171,Z6034,Z2171,Z2171⟩,⟨Z2967,Z6714,Z2967,Z2967⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4037 u8 8) u72 72),Z7498,(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1474 29),(R (R Z4852 u8 8) u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2326 109),Z6190,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3061,Z6834,Z3061,Z3061⟩⟩,⟨⟨(R Z983 u84 84),Z4370,(R Z7590 u108 108),(R Z983 u84 84)⟩,⟨Z1604,Z5258,Z1604,Z1604⟩,⟨(R u113 Z2515 113),Z6404,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3325,Z6959,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3679,(R Z7138 u108 108),(R u65 Z70 65)⟩,⟨Z1186,Z4583,(R Z7748 u108 108),Z1186⟩,⟨(R u38 Z1936 38),Z5844,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2778,Z6578,Z2778,Z2778⟩⟩,⟨⟨(R Z352 u103 103),Z3875,Z7320,(R Z352 u103 103)⟩,⟨Z1380,(R (R Z4772 u8 8) u72 72),Z1380,Z1380⟩,⟨Z2203,(R Z6074 u108 108),Z2203,Z2203⟩,⟨Z2990,Z6738,Z2990,Z2990⟩⟩,⟨⟨(R u80 Z708 80),Z4165,Z7516,(R u80 Z708 80)⟩,⟨(R u93 Z1495 93),(R (R Z4888 u8 8) u72 72),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2361 109),Z6226,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R Z3099 u108 108) u128 128),(R Z6856 u108 108),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u20 Z1001 20),Z4415,Z7625,(R u20 Z1001 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5488,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2549 113),Z6434,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3417,Z6979,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3726,Z7206,(R u65 Z117 65)⟩,⟨(R u120 Z1231 120),Z4668,(R Z7777 u108 108),(R u120 Z1231 120)⟩,⟨(R u39 (R Z2001 u37 37) 39),Z5962,(R u39 (R Z2001 u37 37) 39),(R u39 (R Z2001 u37 37) 39)⟩,⟨(R u120 Z2867 120),Z6620,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z495,(R (R Z3984 u8 8) u72 72),Z7347,Z495⟩,⟨Z1403,(R (R Z4808 u8 8) u72 72),Z1403,Z1403⟩,⟨(R Z2240 u108 108),Z6114,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3024,Z6793,Z3024,Z3024⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4231,Z7537,(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1527 93),Z5108,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2412 109),Z6272,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3202,Z6887,Z3202,Z3202⟩⟩,⟨⟨(R u93 Z1088 93),Z4459,Z7650,(R u93 Z1088 93)⟩,⟨Z1789,Z5598,Z1789,Z1789⟩,⟨(R u49 Z2586 49),Z6472,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3465,Z7003,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3589,Z7083,(R u65 Z25 65)⟩,⟨Z1134,Z4507,Z7695,Z1134⟩,⟨Z1829,Z5700,Z1829,Z1829⟩,⟨(R u120 Z2660 120),Z6514,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u65 Z233 65),Z3774,Z7248,(R u65 Z233 65)⟩,⟨Z1324,Z4707,(R Z7824 u108 108),Z1324⟩,⟨Z2136,Z6006,Z2136,Z2136⟩,⟨(R u113 Z2927 113),Z6674,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4012 u8 8) u72 72),Z7383,(R u76 Z548 76)⟩,⟨Z1440,(R (R Z4835 u8 8) u72 72),Z1440,Z1440⟩,⟨(R u109 Z2314 109),Z6154,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3048,Z6819,Z3048,Z3048⟩⟩,⟨⟨Z926,Z4343,Z7572,Z926⟩,⟨(R u29 Z1568 29),Z5233,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2499 49),Z6372,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u64 Z3276 64),Z6926,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3639,Z7108,(R u1 Z42 1)⟩,⟨Z1158,Z4544,Z7725,Z1158⟩,⟨Z1854,Z5768,Z1854,Z1854⟩,⟨(R u38 Z2742 38),Z6550,(R u38 Z2742 38),(R u38 Z2742 38)⟩⟩,⟨⟨Z314,Z3848,Z7278,Z314⟩,⟨Z1354,(R (R Z4756 u8 8) u72 72),Z1354,Z1354⟩,⟨(R Z2183 u108 108),Z6050,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2973,Z6721,Z2973,Z2973⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z4042 u8 8) u72 72),Z7503,(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 Z1483 29),(R (R Z4857 u8 8) u72 72),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 (R u38 Z2331 38) 45),Z6198,(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,⟨(R u64 Z3065 64),Z6842,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z988,Z4379,(R Z7598 u108 108),Z988⟩,⟨(R u80 Z1638 80),Z5266,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2519 113),Z6412,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3333,(R Z6964 u108 108),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3688,(R Z7152 u108 108),(R u1 Z89 1)⟩,⟨Z1195,Z4649,(R Z7752 u108 108),Z1195⟩,⟨(R u38 Z1943 38),Z5852,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u39 Z2803 39),Z6584,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u1 Z421 1),Z3881,(R Z7325 u108 108),(R u1 Z421 1)⟩,⟨Z1384,(R (R Z4778 u8 8) u72 72),Z1384,Z1384⟩,⟨Z2211,Z6078,Z2211,Z2211⟩,⟨Z2995,Z6743,Z2995,Z2995⟩⟩,⟨⟨Z724,Z4194,Z7520,Z724⟩,⟨(R u93 Z1499 93),(R (R Z4893 u8 8) u72 72),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2383 45),Z6246,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R (R Z3103 u108 108) u128 128),Z6861,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨(R u20 Z1005 20),Z4420,Z7635,(R u20 Z1005 20)⟩,⟨Z1736,Z5527,Z1736,Z1736⟩,⟨(R u113 Z2553 113),Z6444,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3428,Z6984,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3732,Z7210,(R u65 Z127 65)⟩,⟨Z1254,Z4676,Z7782,Z1254⟩,⟨(R u39 (R u38 Z2031 38) 39),Z5974,(R u39 (R u38 Z2031 38) 39),(R u39 (R u38 Z2031 38) 39)⟩,⟨(R u120 Z2873 120),(R Z6632 u108 108),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z3994 u8 8) u72 72),Z7356,(R u76 Z500 76)⟩,⟨Z1408,(R (R Z4813 u8 8) u72 72),Z1408,Z1408⟩,⟨Z2245,Z6122,Z2245,Z2245⟩,⟨Z3029,Z6797,Z3029,Z3029⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4243,Z7542,(R u80 (R u76 Z816 76) 80)⟩,⟨(R u93 Z1531 93),Z5120,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2433 u103 103),Z6282,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R Z3208 u128 128),(R Z6894 u108 108),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z1099,Z4466,Z7655,Z1099⟩,⟨(R Z1812 u103 103),Z5616,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2590 49),Z6480,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3498,(R Z7016 u108 108),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3531,Z7022,(R u1 Z5 1)⟩,⟨Z1114,Z4486,(R Z7669 u108 108),Z1114⟩,⟨Z1818,Z5645,Z1818,Z1818⟩,⟨(R u113 Z2605 113),Z6494,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z141,Z3741,Z7221,Z141⟩,⟨(R u93 Z1286 93),Z4687,Z7794,(R u93 Z1286 93)⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),Z5984,(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨(R u120 Z2885 120),(R Z6642 u108 108),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨Z524,(R (R Z4000 u8 8) u72 72),(R Z7363 u108 108),Z524⟩,⟨Z1413,(R (R Z4820 u8 8) u72 72),Z1413,Z1413⟩,⟨Z2254,Z6132,Z2254,Z2254⟩,⟨Z3034,Z6803,Z3034,Z3034⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4251,(R Z7550 u108 108),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1536 93),Z5156,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u64 Z2452 64),Z6352,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨(R Z3258 u128 128),Z6907,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3613,(R Z7088 u108 108),(R u65 Z30 65)⟩,⟨Z1141,Z4516,Z7703,Z1141⟩,⟨Z1834,Z5716,Z1834,Z1834⟩,⟨(R Z2678 u84 84),Z6528,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u38 Z265 38),Z3813,Z7253,(R u38 Z265 38)⟩,⟨Z1332,Z4726,Z7844,Z1332⟩,⟨Z2152,Z6016,Z2152,Z2152⟩,⟨Z2942,Z6684,Z2942,Z2942⟩⟩,⟨⟨Z564,(R (R Z4026 u8 8) u72 72),Z7490,Z564⟩,⟨(R u76 Z1449 76),(R (R Z4842 u8 8) u72 72),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2319 109),Z6170,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 Z3053 64),Z6824,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R Z933 u84 84),Z4358,Z7579,(R Z933 u84 84)⟩,⟨(R u93 Z1583 93),Z5245,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2508 113),Z6384,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u64 (R Z3286 u56 56) 64),Z6950,(R u64 (R Z3286 u56 56) 64),(R u64 (R Z3286 u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3649,(R Z7121 u108 108),(R u65 Z63 65)⟩,⟨Z1170,Z4551,Z7737,Z1170⟩,⟨(R Z1865 u108 108),Z5776,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2756 u56 56),Z6560,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z321 u8 8),Z3856,Z7309,(R Z321 u8 8)⟩,⟨Z1359,(R (R Z4763 u8 8) u72 72),Z1359,Z1359⟩,⟨(R Z2188 u108 108),Z6060,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2983,Z6727,Z2983,Z2983⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4048 u8 8) u72 72),Z7508,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1488 93),(R (R Z4865 u8 8) u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2336 45),(R Z6208 u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u64 Z3070 64),Z6848,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u20 Z994 20),Z4402,(R Z7612 u108 108),(R u20 Z994 20)⟩,⟨(R Z1654 u128 128),Z5305,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2525 49),Z6420,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3352,Z6972,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3715,Z7176,(R u1 Z100 1)⟩,⟨Z1200,Z4655,(R Z7769 u108 108),Z1200⟩,⟨(R u38 (R Z1949 u37 37) 38),Z5867,(R u38 (R Z1949 u37 37) 38),(R u38 (R Z1949 u37 37) 38)⟩,⟨(R u120 Z2815 120),Z6606,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z465,Z3887,Z7334,Z465⟩,⟨Z1391,(R (R Z4799 u8 8) u72 72),Z1391,Z1391⟩,⟨Z2231,Z6088,Z2231,Z2231⟩,⟨Z3005,Z6758,Z3005,Z3005⟩⟩,⟨⟨(R Z748 u16 16),Z4206,Z7526,(R Z748 u16 16)⟩,⟨(R u29 Z1504 29),(R (R Z4902 u8 8) u72 72),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2394 45),Z6256,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6867 u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z1042,Z4432,Z7641,Z1042⟩,⟨(R Z1761 u102 102),Z5544,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2558 113),Z6458,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3455,Z6992,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3564,Z7039,(R u1 Z18 1)⟩,⟨Z1120,Z4494,Z7680,Z1120⟩,⟨Z1822,Z5660,Z1822,Z1822⟩,⟨(R u113 Z2615 113),Z6500,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3761,Z7229,(R (R Z190 u72 72) u84 84)⟩,⟨Z1304,Z4698,(R Z7800 u108 108),Z1304⟩,⟨(R u45 Z2096 45),Z5992,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R (R u120 Z2890 120) u128 128),Z6656,(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4004 u8 8) u72 72),(R Z7370 u108 108),(R Z534 u12 12)⟩,⟨(R u20 Z1418 20),(R (R Z4825 u8 8) u72 72),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R Z2265 u12 12),(R Z6142 u108 108),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3041,Z6809,Z3041,Z3041⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4318,Z7559,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1555 29),Z5211,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6358,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3263,Z6913,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z35,Z3618,Z7093,Z35⟩,⟨Z1145,Z4531,(R Z7712 u108 108),Z1145⟩,⟨Z1838,Z5740,Z1838,Z1838⟩,⟨(R u113 Z2713 113),Z6538,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3823,Z7266,(R Z294 u72 72)⟩,⟨Z1344,Z4730,Z1344,Z1344⟩,⟨Z2159,Z6024,Z2159,Z2159⟩,⟨Z2959,Z6696,Z2959,Z2959⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4030 u8 8) u72 72),(R Z7494 u108 108),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u76 Z1458 76),(R (R Z4847 u8 8) u72 72),(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u109 Z2323 109),Z6184,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 Z3058 64),Z6831,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R u20 Z942 20),Z4366,Z7583,(R u20 Z942 20)⟩,⟨(R u93 Z1593 93),Z5253,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2512 113),Z6394,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3320,Z6954,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3672,Z7131,(R u65 Z67 65)⟩,⟨Z1180,Z4567,Z7742,Z1180⟩,⟨(R Z1870 u108 108),Z5787,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u120 Z2771 120),Z6572,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3868,(R Z7313 u108 108),(R (R Z349 u72 72) u103 103)⟩,⟨Z1368,(R (R Z4769 u8 8) u72 72),Z1368,Z1368⟩,⟨Z2197,Z6068,Z2197,Z2197⟩,⟨Z2987,Z6734,Z2987,Z2987⟩⟩,⟨⟨(R Z694 u16 16),Z4146,Z7513,(R Z694 u16 16)⟩,⟨(R u93 Z1492 93),(R (R Z4884 u8 8) u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2356 109),Z6216,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3082,Z6852,Z3082,Z3082⟩⟩,⟨⟨(R u20 Z998 20),Z4411,Z7618,(R u20 Z998 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5437,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2530 49),Z6428,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3384,Z6976,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3722,Z7203,(R u1 Z104 1)⟩,⟨(R u20 Z1206 20),Z4664,Z7773,(R u20 Z1206 20)⟩,⟨(R u39 Z1996 39),Z5956,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u120 Z2822 120),Z6614,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z3980 u8 8) u72 72),Z7343,(R Z483 u12 12)⟩,⟨Z1396,(R (R Z4803 u8 8) u72 72),Z1396,Z1396⟩,⟨(R Z2237 u108 108),Z6102,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3020,(R Z6772 u108 108),Z3020,Z3020⟩⟩,⟨⟨Z776,Z4226,Z7533,Z776⟩,⟨(R u29 Z1508 29),Z5099,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2398 45),(R Z6266 u108 108),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3158,Z6874,Z3158,Z3158⟩⟩,⟨⟨(R u93 Z1077 93),Z4447,Z7646,(R u93 Z1077 93)⟩,⟨(R u39 Z1770 39),Z5586,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2577 49),(R Z6466 u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3462,Z6997,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3574,Z7056,(R u65 Z22 65)⟩,⟨Z1131,Z4503,Z7691,Z1131⟩,⟨Z1826,Z5690,Z1826,Z1826⟩,⟨(R u20 Z2648 20),(R Z6508 u108 108),(R u20 Z2648 20),(R u20 Z2648 20)⟩⟩,⟨⟨(R u65 Z221 65),Z3765,(R Z7241 u108 108),(R u65 Z221 65)⟩,⟨Z1321,Z4703,(R Z7820 u108 108),Z1321⟩,⟨(R u109 Z2121 109),Z6000,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2895 49),Z6664,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u76 Z544 76),(R (R Z4008 u8 8) u72 72),(R Z7379 u108 108),(R u76 Z544 76)⟩,⟨Z1426,(R (R Z4831 u8 8) u72 72),Z1426,Z1426⟩,⟨(R u45 Z2307 45),Z6148,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3045,Z6813,Z3045,Z3045⟩⟩,⟨⟨(R u20 Z894 20),Z4326,Z7569,(R u20 Z894 20)⟩,⟨(R u29 Z1565 29),Z5224,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2493 49),Z6367,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u64 Z3270 64),Z6921,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3633,Z7099,(R u1 Z39 1)⟩,⟨Z1149,Z4536,(R Z7716 u108 108),Z1149⟩,⟨Z1848,Z5750,Z1848,Z1848⟩,⟨(R u113 Z2726 113),(R Z6544 u108 108),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z298 u102 102),Z3833,(R Z7273 u108 108),(R Z298 u102 102)⟩,⟨Z1350,(R (R Z4753 u8 8) u72 72),Z1350,Z1350⟩,⟨Z2179,Z6035,Z2179,Z2179⟩,⟨Z2969,Z6715,Z2969,Z2969⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z4038 u8 8) u72 72),Z7499,(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 Z1476 29),(R (R Z4853 u8 8) u72 72),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2328 109),Z6192,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3062,Z6839,Z3062,Z3062⟩⟩,⟨⟨(R Z984 u84 84),Z4371,Z7591,(R Z984 u84 84)⟩,⟨Z1606,Z5261,Z1606,Z1606⟩,⟨(R u113 Z2516 113),Z6406,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3326,Z6961,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3680,Z7139,(R u65 Z71 65)⟩,⟨Z1187,Z4584,(R Z7749 u108 108),Z1187⟩,⟨(R u38 Z1937 38),Z5845,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R Z2785 u102 102),Z6579,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z406,Z3878,Z7321,Z406⟩,⟨Z1381,(R (R Z4773 u8 8) u72 72),Z1381,Z1381⟩,⟨Z2205,(R Z6075 u108 108),Z2205,Z2205⟩,⟨Z2991,Z6739,Z2991,Z2991⟩⟩,⟨⟨(R u80 Z711 80),Z4180,Z7517,(R u80 Z711 80)⟩,⟨(R u93 Z1496 93),(R (R Z4889 u8 8) u72 72),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2362 109),Z6238,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3100 u128 128),Z6857,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u20 Z1002 20),Z4416,Z7630,(R u20 Z1002 20)⟩,⟨Z1712,Z5521,Z1712,Z1712⟩,⟨(R u113 Z2550 113),Z6436,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3422,Z6980,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3727,Z7207,(R u65 Z118 65)⟩,⟨(R u120 Z1236 120),Z4670,(R Z7778 u108 108),(R u120 Z1236 120)⟩,⟨(R u39 Z2002 39),Z5964,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u120 Z2869 120),Z6622,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z3990 u8 8) u72 72),Z7351,(R u76 Z496 76)⟩,⟨Z1404,(R (R Z4810 u8 8) u72 72),Z1404,Z1404⟩,⟨Z2241,Z6115,Z2241,Z2241⟩,⟨Z3025,Z6794,Z3025,Z3025⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4232,(R Z7539 u108 108),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1528 93),Z5109,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2420 109),Z6274,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3205 u128 128),Z6888,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z1091,Z4460,Z7652,Z1091⟩,⟨Z1799,Z5603,Z1799,Z1799⟩,⟨(R u49 Z2587 49),Z6474,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3467,Z7004,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3591,Z7084,(R u65 Z26 65)⟩,⟨Z1135,Z4510,Z7697,Z1135⟩,⟨Z1830,Z5705,Z1830,Z1830⟩,⟨Z2662,Z6516,Z2662,Z2662⟩⟩,⟨⟨Z244,Z3793,Z7249,Z244⟩,⟨Z1327,Z4708,(R Z7825 u108 108),Z1327⟩,⟨Z2138,Z6008,Z2138,Z2138⟩,⟨(R u113 Z2928 113),Z6676,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z550,(R (R Z4022 u8 8) u72 72),Z7386,Z550⟩,⟨(R u76 Z1442 76),(R (R Z4836 u8 8) u72 72),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2315 109),Z6156,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3049,Z6820,Z3049,Z3049⟩⟩,⟨⟨Z927,Z4345,Z7573,Z927⟩,⟨(R u29 Z1569 29),Z5234,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2500 49),(R Z6374 u108 108),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R u64 Z3277 64),Z6946,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3641,(R Z7111 u108 108),(R u1 Z43 1)⟩,⟨Z1160,Z4546,Z7733,Z1160⟩,⟨Z1856,Z5771,Z1856,Z1856⟩,⟨(R u38 Z2751 38),Z6552,(R u38 Z2751 38),(R u38 Z2751 38)⟩⟩,⟨⟨(R u39 Z315 39),Z3850,Z7284,(R u39 Z315 39)⟩,⟨Z1355,(R (R Z4757 u8 8) u72 72),Z1355,Z1355⟩,⟨(R Z2184 u108 108),Z6052,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2975,Z6722,Z2975,Z2975⟩⟩,⟨⟨Z618,(R (R Z4043 u8 8) u72 72),Z7504,Z618⟩,⟨(R u93 Z1484 93),(R (R Z4858 u8 8) u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2332 45),Z6200,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3066,Z6843,Z3066,Z3066⟩⟩,⟨⟨(R u20 Z990 20),Z4383,Z7599,(R u20 Z990 20)⟩,⟨(R u80 Z1640 80),Z5274,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2521 113),Z6414,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3335,Z6965,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3707,(R Z7153 u108 108),(R u1 Z90 1)⟩,⟨Z1196,Z4650,Z7754,Z1196⟩,⟨(R u38 (R Z1945 u37 37) 38),Z5856,(R u38 (R Z1945 u37 37) 38),(R u38 (R Z1945 u37 37) 38)⟩,⟨Z2805,Z6588,Z2805,Z2805⟩⟩,⟨⟨(R u65 Z434 65),Z3882,Z7326,(R u65 Z434 65)⟩,⟨Z1385,(R (R Z4779 u8 8) u72 72),Z1385,Z1385⟩,⟨Z2212,Z6079,Z2212,Z2212⟩,⟨Z2996,Z6746,Z2996,Z2996⟩⟩,⟨⟨Z741,Z4196,Z7522,Z741⟩,⟨Z1500,(R (R Z4895 u8 8) u72 72),Z1500,Z1500⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6248,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨(R (R Z3104 u108 108) u128 128),(R Z6863 u108 108),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨(R u20 Z1006 20),Z4422,(R Z7636 u108 108),(R u20 Z1006 20)⟩,⟨Z1752,Z5530,Z1752,Z1752⟩,⟨(R u113 Z2554 113),Z6450,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3430,(R Z6985 u108 108),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3733,Z7215,(R u65 Z128 65)⟩,⟨(R u29 Z1255 29),Z4682,Z7783,(R u29 Z1255 29)⟩,⟨(R u39 (R u38 Z2032 38) 39),Z5976,(R u39 (R u38 Z2032 38) 39),(R u39 (R u38 Z2032 38) 39)⟩,⟨(R u120 Z2876 120),(R Z6634 u108 108),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z3995 u8 8) u72 72),Z7357,(R u76 Z501 76)⟩,⟨Z1409,(R (R Z4814 u8 8) u72 72),Z1409,Z1409⟩,⟨Z2247,Z6124,Z2247,Z2247⟩,⟨Z3030,Z6798,Z3030,Z3030⟩⟩,⟨⟨(R u80 Z819 80),Z4246,Z7543,(R u80 Z819 80)⟩,⟨(R u93 Z1532 93),Z5138,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2435,Z6284,Z2435,Z2435⟩,⟨Z3209,Z6895,Z3209,Z3209⟩⟩,⟨⟨Z1102,Z4467,Z7658,Z1102⟩,⟨(R Z1813 u103 103),Z5633,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2591 49),Z6482,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3500,(R Z7017 u108 108),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3536,Z7023,(R u1 Z9 1)⟩,⟨Z1116,Z4487,(R Z7670 u108 108),Z1116⟩,⟨Z1819,Z5653,Z1819,Z1819⟩,⟨(R u113 Z2612 113),Z6496,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),Z3756,Z7222,(R (R Z163 u8 8) u12 12)⟩,⟨(R u93 Z1287 93),Z4689,(R Z7797 u108 108),(R u93 Z1287 93)⟩,⟨Z2083,Z5986,Z2083,Z2083⟩,⟨(R (R u120 Z2887 120) u128 128),(R Z6644 u108 108),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z529,(R (R Z4001 u8 8) u72 72),Z7364,Z529⟩,⟨Z1414,(R (R Z4821 u8 8) u72 72),Z1414,Z1414⟩,⟨Z2256,Z6136,Z2256,Z2256⟩,⟨Z3035,Z6806,Z3035,Z3035⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4252,Z7552,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1552,Z5175,Z1552,Z1552⟩,⟨(R Z2457 u16 16),Z6354,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3259 u128 128),(R Z6910 u108 108),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3614,Z7089,(R u65 Z31 65)⟩,⟨Z1142,Z4526,(R Z7705 u108 108),Z1142⟩,⟨Z1835,Z5732,Z1835,Z1835⟩,⟨Z2681,Z6534,Z2681,Z2681⟩⟩,⟨⟨(R u38 Z267 38),Z3817,(R Z7258 u108 108),(R u38 Z267 38)⟩,⟨Z1335,Z4727,Z7846,Z1335⟩,⟨Z2156,Z6018,Z2156,Z2156⟩,⟨Z2946,Z6690,Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z4027 u8 8) u72 72),Z7491,(R u80 (R u76 Z592 76) 80)⟩,⟨(R u76 Z1451 76),(R (R Z4843 u8 8) u72 72),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2320 109),Z6172,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3054,Z6826,Z3054,Z3054⟩⟩,⟨⟨Z934,Z4359,Z7580,Z934⟩,⟨(R u93 Z1590 93),Z5247,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2509 113),Z6386,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3317,Z6951,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3651,Z7122,(R u65 Z64 65)⟩,⟨Z1172,Z4552,Z7738,Z1172⟩,⟨(R Z1866 u108 108),Z5780,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u120 Z2762 120),Z6562,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z343,Z3857,Z7310,Z343⟩,⟨Z1360,(R (R Z4765 u8 8) u72 72),Z1360,Z1360⟩,⟨Z2189,Z6062,Z2189,Z2189⟩,⟨Z2984,Z6728,Z2984,Z2984⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4122,Z7509,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1489 93),(R (R Z4866 u8 8) u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 (R u38 Z2337 38) 45),Z6210,(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,⟨(R u64 Z3071 64),(R Z6849 u108 108),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u20 Z995 20),Z4403,(R Z7613 u108 108),(R u20 Z995 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5419,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2526 49),(R Z6422 u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3355,Z6973,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3716,Z7180,(R u1 Z101 1)⟩,⟨Z1201,Z4656,Z7770,Z1201⟩,⟨(R u39 Z1983 39),Z5868,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u120 Z2817 120),Z6608,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z476,Z3889,(R Z7336 u108 108),Z476⟩,⟨Z1393,(R (R Z4800 u8 8) u72 72),Z1393,Z1393⟩,⟨Z2232,Z6090,Z2232,Z2232⟩,⟨Z3006,Z6769,Z3006,Z3006⟩⟩,⟨⟨Z750,Z4207,Z7527,Z750⟩,⟨(R u29 Z1505 29),(R (R Z4903 u8 8) u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2395 45),Z6260,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6869,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u29 Z1044 29),Z4442,Z7643,(R u29 Z1044 29)⟩,⟨Z1762,Z5545,Z1762,Z1762⟩,⟨Z2574,Z6460,Z2574,Z2574⟩,⟨Z3456,(R Z6994 u108 108),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3566,Z7048,(R u65 Z19 65)⟩,⟨Z1122,Z4495,Z7688,Z1122⟩,⟨Z1823,Z5662,Z1823,Z1823⟩,⟨(R u113 Z2616 113),Z6502,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z194,Z3762,(R Z7231 u108 108),Z194⟩,⟨Z1307,Z4699,(R Z7801 u108 108),Z1307⟩,⟨(R u109 Z2110 109),Z5994,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R u120 Z2891 120) u128 128),Z6658,(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4005 u8 8) u72 72),Z7375,(R Z536 u12 12)⟩,⟨Z1420,(R (R Z4826 u8 8) u72 72),Z1420,Z1420⟩,⟨(R Z2266 u12 12),(R Z6143 u108 108),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3042,Z6810,Z3042,Z3042⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4319,Z7564,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1556 29),Z5212,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2490 49),Z6359,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u64 Z3265 64),Z6918,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3619,Z7095,(R u1 Z36 1)⟩,⟨Z1146,Z4532,(R Z7713 u108 108),Z1146⟩,⟨Z1844,Z5744,Z1844,Z1844⟩,⟨(R u113 Z2714 113),Z6540,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3824,Z7267,(R (R Z295 u72 72) u102 102)⟩,⟨Z1347,Z4731,Z1347,Z1347⟩,⟨Z2161,Z6030,Z2161,Z2161⟩,⟨Z2962,Z6704,Z2962,Z2962⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z4031 u8 8) u72 72),Z7495,(R u80 (R u76 Z597 76) 80)⟩,⟨(R Z1461 u84 84),(R (R Z4848 u8 8) u72 72),(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R u109 Z2324 109),Z6186,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3059 64),(R Z6832 u108 108),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z962,Z4367,Z7586,Z962⟩,⟨(R u93 Z1594 93),Z5255,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2513 113),Z6396,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3323,Z6955,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3674,Z7133,(R u65 Z68 65)⟩,⟨Z1181,Z4568,Z7743,Z1181⟩,⟨(R u109 Z1917 109),Z5840,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2773 120),(R Z6574 u108 108),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3873,Z7314,(R (R Z350 u72 72) u103 103)⟩,⟨Z1369,(R (R Z4770 u8 8) u72 72),Z1369,Z1369⟩,⟨Z2198,Z6070,Z2198,Z2198⟩,⟨Z2988,Z6735,Z2988,Z2988⟩⟩,⟨⟨(R Z695 u16 16),Z4152,Z7514,(R Z695 u16 16)⟩,⟨(R u93 Z1493 93),(R (R Z4886 u8 8) u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2358 109),Z6222,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3087,Z6853,Z3087,Z3087⟩⟩,⟨⟨(R u20 Z999 20),Z4412,Z7620,(R u20 Z999 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5466,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2531 49),Z6430,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3412,Z6977,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3724,Z7204,(R u65 Z115 65)⟩,⟨(R u20 Z1212 20),Z4666,Z7774,(R u20 Z1212 20)⟩,⟨(R u39 (R Z1998 u37 37) 39),Z5958,(R u39 (R Z1998 u37 37) 39),(R u39 (R Z1998 u37 37) 39)⟩,⟨Z2828,Z6616,Z2828,Z2828⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z3982 u8 8) u72 72),Z7344,(R u76 Z486 76)⟩,⟨Z1400,(R (R Z4806 u8 8) u72 72),Z1400,Z1400⟩,⟨(R Z2238 u108 108),Z6108,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3022,Z6773,Z3022,Z3022⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4227,Z7534,(R u80 (R u76 Z804 76) 80)⟩,⟨(R u29 Z1509 29),Z5103,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2409 109),(R Z6268 u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u64 Z3169 64),Z6876,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u93 Z1082 93),Z4450,Z7647,(R u93 Z1082 93)⟩,⟨(R u39 Z1782 39),Z5591,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2578 49),(R Z6468 u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3463,Z6999,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,Z7064,(R u65 Z23 65)⟩,⟨Z1132,Z4504,Z7692,Z1132⟩,⟨Z1827,Z5695,Z1827,Z1827⟩,⟨(R Z2649 u56 56),Z6510,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R u65 Z226 65),Z3767,Z7242,(R u65 Z226 65)⟩,⟨Z1322,Z4704,(R Z7821 u108 108),Z1322⟩,⟨(R u109 Z2122 109),(R Z6002 u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2916,Z6666,Z2916,Z2916⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z4009 u8 8) u72 72),(R Z7380 u108 108),(R u76 Z545 76)⟩,⟨(R u20 Z1428 20),(R (R Z4832 u8 8) u72 72),(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨(R u45 (R Z2312 u37 37) 45),Z6150,(R u45 (R Z2312 u37 37) 45),(R u45 (R Z2312 u37 37) 45)⟩,⟨Z3046,Z6815,Z3046,Z3046⟩⟩,⟨⟨Z900,Z4327,Z7570,Z900⟩,⟨(R u29 Z1566 29),Z5225,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2496 49),Z6368,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u64 Z3271 64),Z6922,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3635,(R Z7100 u108 108),(R u1 Z40 1)⟩,⟨Z1154,Z4542,Z7718,Z1154⟩,⟨Z1850,Z5751,Z1850,Z1850⟩,⟨Z2731,Z6546,Z2731,Z2731⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3843,(R Z7274 u108 108),(R (R Z299 u72 72) u102 102)⟩,⟨Z1352,(R (R Z4754 u8 8) u72 72),Z1352,Z1352⟩,⟨Z2180,Z6036,Z2180,Z2180⟩,⟨Z2970,Z6718,Z2970,Z2970⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4039 u8 8) u72 72),Z7501,(R u76 Z605 76)⟩,⟨(R u29 Z1477 29),(R (R Z4854 u8 8) u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2329,Z6194,Z2329,Z2329⟩,⟨(R u64 Z3063 64),Z6840,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z985 u84 84),Z4374,Z7592,(R Z985 u84 84)⟩,⟨(R u64 Z1624 64),Z5263,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2517 113),Z6408,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3327,Z6962,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z87,Z3682,(R Z7145 u108 108),Z87⟩,⟨Z1191,Z4587,(R Z7750 u108 108),Z1191⟩,⟨(R u38 Z1940 38),Z5850,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2787,Z6580,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z408 1),Z3879,Z7322,(R u1 Z408 1)⟩,⟨Z1382,(R (R Z4774 u8 8) u72 72),Z1382,Z1382⟩,⟨Z2209,(R Z6076 u108 108),Z2209,Z2209⟩,⟨Z2993,(R Z6741 u108 108),Z2993,Z2993⟩⟩,⟨⟨Z714,Z4186,Z7518,Z714⟩,⟨(R u93 Z1497 93),(R (R Z4891 u8 8) u72 72),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2365 109),Z6242,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R (R Z3101 u108 108) u128 128),Z6858,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R u20 Z1003 20),Z4418,Z7633,(R u20 Z1003 20)⟩,⟨(R u38 Z1723 38),Z5525,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2551 113),Z6438,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3424,Z6982,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3729,(R Z7208 u108 108),(R u65 Z125 65)⟩,⟨(R u120 Z1242 120),Z4671,(R Z7779 u108 108),(R u120 Z1242 120)⟩,⟨(R u39 (R Z2003 u37 37) 39),Z5966,(R u39 (R Z2003 u37 37) 39),(R u39 (R Z2003 u37 37) 39)⟩,⟨(R u120 Z2870 120),Z6624,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u76 Z497 76),(R (R Z3991 u8 8) u72 72),Z7353,(R u76 Z497 76)⟩,⟨Z1406,(R (R Z4811 u8 8) u72 72),Z1406,Z1406⟩,⟨Z2243,Z6118,Z2243,Z2243⟩,⟨Z3026,Z6795,Z3026,Z3026⟩⟩,⟨⟨(R u80 Z813 80),Z4235,Z7540,(R u80 Z813 80)⟩,⟨(R u93 Z1529 93),Z5113,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2421 109),Z6276,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3206 u128 128),Z6889,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z1095,Z4462,(R Z7653 u108 108),Z1095⟩,⟨Z1800,Z5610,Z1800,Z1800⟩,⟨(R u49 Z2588 49),Z6476,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3489,Z7007,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3593,Z7085,(R u65 Z27 65)⟩,⟨Z1137,Z4511,(R Z7698 u108 108),Z1137⟩,⟨Z1831,Z5706,Z1831,Z1831⟩,⟨(R u120 Z2665 120),Z6518,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z247,Z3794,(R Z7250 u108 108),Z247⟩,⟨Z1328,Z4722,(R Z7830 u108 108),Z1328⟩,⟨Z2140,Z6010,Z2140,Z2140⟩,⟨(R u113 Z2933 113),Z6678,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z554,(R (R Z4023 u8 8) u72 72),Z7390,Z554⟩,⟨Z1443,(R (R Z4837 u8 8) u72 72),Z1443,Z1443⟩,⟨(R u109 Z2316 109),Z6158,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3050,Z6821,Z3050,Z3050⟩⟩,⟨⟨(R Z930 u84 84),Z4347,Z7575,(R Z930 u84 84)⟩,⟨(R u93 Z1580 93),Z5237,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2505 49),Z6378,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u64 Z3280 64),Z6947,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3642,Z7112,(R u1 Z44 1)⟩,⟨Z1161,Z4547,(R Z7734 u108 108),Z1161⟩,⟨Z1857,Z5772,Z1857,Z1857⟩,⟨Z2752,Z6554,Z2752,Z2752⟩⟩,⟨⟨Z317,Z3852,Z7285,Z317⟩,⟨Z1356,(R (R Z4758 u8 8) u72 72),Z1356,Z1356⟩,⟨(R Z2185 u108 108),Z6054,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2976,(R Z6724 u108 108),Z2976,Z2976⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4044 u8 8) u72 72),(R Z7505 u108 108),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1485 93),(R (R Z4861 u8 8) u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2333 45),Z6202,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3067,Z6844,Z3067,Z3067⟩⟩,⟨⟨(R u20 Z991 20),Z4394,Z7600,(R u20 Z991 20)⟩,⟨(R u80 Z1644 80),Z5292,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2522,Z6415,Z2522,Z2522⟩,⟨Z3337,Z6966,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3708,(R Z7154 u108 108),(R u1 Z91 1)⟩,⟨Z1197,Z4651,Z7756,Z1197⟩,⟨(R u38 (R Z1946 u37 37) 38),Z5860,(R u38 (R Z1946 u37 37) 38),(R u38 (R Z1946 u37 37) 38)⟩,⟨(R u39 Z2806 39),Z6592,(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨(R u65 Z441 65),Z3884,Z7328,(R u65 Z441 65)⟩,⟨Z1386,(R (R Z4781 u8 8) u72 72),Z1386,Z1386⟩,⟨Z2215,Z6080,Z2215,Z2215⟩,⟨Z2997,Z6752,Z2997,Z2997⟩⟩,⟨⟨(R Z745 u16 16),Z4198,Z7523,(R Z745 u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z4896 u8 8) u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2385 45),Z6250,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6864 u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u20 Z1007 20),Z4423,Z7637,(R u20 Z1007 20)⟩,⟨Z1753,Z5531,Z1753,Z1753⟩,⟨(R u113 Z2555 113),Z6452,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3451,Z6986,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3735,Z7217,(R u65 Z129 65)⟩,⟨(R u29 Z1260 29),Z4683,Z7785,(R u29 Z1260 29)⟩,⟨(R u39 Z2035 39),Z5978,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u120 Z2878 120),(R Z6636 u108 108),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z504,(R (R Z3996 u8 8) u72 72),Z7358,Z504⟩,⟨Z1410,(R (R Z4815 u8 8) u72 72),Z1410,Z1410⟩,⟨Z2248,Z6126,Z2248,Z2248⟩,⟨Z3031,(R Z6799 u108 108),Z3031,Z3031⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4247,Z7544,(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1533 93),Z5141,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2440,Z6286,Z2440,Z2440⟩,⟨Z3211,Z6901,Z3211,Z3211⟩⟩,⟨⟨Z1107,Z4468,(R Z7660 u108 108),Z1107⟩,⟨(R Z1814 u103 103),Z5635,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2602 113),Z6484,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3505,(R Z7018 u108 108),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3540,Z7024,(R u1 Z15 1)⟩,⟨Z1117,Z4490,(R Z7671 u108 108),Z1117⟩,⟨Z1820,Z5656,Z1820,Z1820⟩,⟨(R u113 Z2613 113),Z6498,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3758,Z7227,(R u76 Z176 76)⟩,⟨(R u93 Z1292 93),Z4691,(R Z7798 u108 108),(R u93 Z1292 93)⟩,⟨(R u45 Z2084 45),Z5988,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R u120 Z2888 120) u128 128),(R Z6648 u108 108),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨Z531,(R (R Z4002 u8 8) u72 72),Z7365,Z531⟩,⟨(R u20 Z1415 20),(R (R Z4823 u8 8) u72 72),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2259,Z6138,Z2259,Z2259⟩,⟨Z3037,Z6807,Z3037,Z3037⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4314,Z7554,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1553,Z5176,Z1553,Z1553⟩,⟨(R u80 Z2470 80),Z6356,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R Z3260 u128 128),Z6911,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3615,Z7091,(R u65 Z32 65)⟩,⟨Z1143,Z4527,Z7706,Z1143⟩,⟨Z1836,Z5735,Z1836,Z1836⟩,⟨(R u49 Z2682 49),Z6535,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z281,Z3818,Z7259,Z281⟩,⟨Z1341,Z4728,Z1341,Z1341⟩,⟨Z2157,Z6020,Z2157,Z2157⟩,⟨Z2947,Z6692,Z2947,Z2947⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4028 u8 8) u72 72),Z7492,(R u76 Z593 76)⟩,⟨Z1452,(R (R Z4844 u8 8) u72 72),Z1452,Z1452⟩,⟨(R u109 Z2321 109),Z6178,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3055,Z6829,Z3055,Z3055⟩⟩,⟨⟨Z936,Z4360,(R Z7581 u108 108),Z936⟩,⟨(R u93 Z1591 93),Z5248,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2510 113),Z6388,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3318,(R Z6952 u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3656,Z7128,(R u65 Z65 65)⟩,⟨Z1175,Z4563,Z7739,Z1175⟩,⟨(R Z1868 u108 108),Z5782,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u120 Z2764 120),Z6564,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z347 u72 72),Z3861,Z7311,(R Z347 u72 72)⟩,⟨Z1362,(R (R Z4766 u8 8) u72 72),Z1362,Z1362⟩,⟨Z2192,Z6064,Z2192,Z2192⟩,⟨Z2985,Z6729,Z2985,Z2985⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4134,Z7510,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1490 93),(R (R Z4867 u8 8) u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 (R u38 Z2338 38) 45),Z6212,(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,⟨Z3072,Z6850,Z3072,Z3072⟩⟩,⟨⟨(R u20 Z996 20),Z4404,(R Z7614 u108 108),(R u20 Z996 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5433,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2527 49),(R Z6424 u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3357,Z6974,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3718,Z7183,(R u1 Z102 1)⟩,⟨(R u20 Z1202 20),Z4662,Z7771,(R u20 Z1202 20)⟩,⟨(R u39 Z1984 39),Z5872,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u120 Z2818 120),Z6610,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z478,(R (R Z3978 u8 8) u72 72),Z7339,Z478⟩,⟨Z1394,(R (R Z4801 u8 8) u72 72),Z1394,Z1394⟩,⟨Z2235,Z6092,Z2235,Z2235⟩,⟨Z3009,Z6770,Z3009,Z3009⟩⟩,⟨⟨(R u80 Z755 80),Z4211,Z7531,(R u80 Z755 80)⟩,⟨(R u29 Z1506 29),Z5059,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6262,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6871,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u93 Z1070 93),Z4443,Z7644,(R u93 Z1070 93)⟩,⟨(R Z1763 u102 102),Z5570,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2575,Z6462,Z2575,Z2575⟩,⟨Z3458,Z6995,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3569,Z7054,(R u65 Z20 65)⟩,⟨Z1124,Z4496,Z7689,Z1124⟩,⟨Z1824,Z5666,Z1824,Z1824⟩,⟨(R u113 Z2617 113),Z6504,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3763,Z7238,(R u1 Z195 1)⟩,⟨Z1315,Z4700,Z7810,Z1315⟩,⟨(R u109 Z2115 109),Z5996,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R u120 Z2892 120) u128 128),Z6660,(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4006 u8 8) u72 72),(R Z7377 u108 108),(R u76 Z541 76)⟩,⟨(R u20 Z1422 20),(R (R Z4827 u8 8) u72 72),(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨(R Z2267 u12 12),(R Z6144 u108 108),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3043,(R Z6811 u108 108),Z3043,Z3043⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4320,Z7567,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1557 29),Z5216,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2491 49),Z6362,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u64 Z3267 64),Z6919,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3620,Z7096,(R u1 Z37 1)⟩,⟨Z1147,Z4534,(R Z7714 u108 108),Z1147⟩,⟨Z1845,Z5745,Z1845,Z1845⟩,⟨(R u113 Z2719 113),(R Z6542 u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3825,Z7269,(R (R Z296 u72 72) u102 102)⟩,⟨Z1348,Z4732,Z1348,Z1348⟩,⟨Z2170,Z6032,Z2170,Z2170⟩,⟨Z2965,Z6713,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4032 u8 8) u72 72),Z7496,(R u76 Z599 76)⟩,⟨(R u29 Z1473 29),(R (R Z4849 u8 8) u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2325 109),Z6188,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3060,Z6833,Z3060,Z3060⟩⟩,⟨⟨Z980,Z4368,Z7588,Z980⟩,⟨(R u93 Z1595 93),Z5257,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2514 113),Z6402,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3324,Z6956,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3675,Z7137,(R u65 Z69 65)⟩,⟨Z1184,Z4579,Z7745,Z1184⟩,⟨(R (R Z1920 u102 102) u103 103),Z5841,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u120 Z2775 120),(R Z6576 u108 108),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3874,Z7318,(R (R Z351 u72 72) u103 103)⟩,⟨Z1370,(R (R Z4771 u8 8) u72 72),Z1370,Z1370⟩,⟨Z2199,Z6072,Z2199,Z2199⟩,⟨Z2989,Z6736,Z2989,Z2989⟩⟩,⟨⟨Z696,Z4162,(R Z7515 u108 108),Z696⟩,⟨(R u93 Z1494 93),(R (R Z4887 u8 8) u72 72),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2359 109),Z6224,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3093,Z6854,Z3093,Z3093⟩⟩,⟨⟨(R u20 Z1000 20),Z4414,Z7621,(R u20 Z1000 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5468,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2532 49),Z6432,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3413,Z6978,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3725,Z7205,(R u65 Z116 65)⟩,⟨Z1229,Z4667,(R Z7776 u108 108),Z1229⟩,⟨(R u39 (R Z1999 u37 37) 39),Z5960,(R u39 (R Z1999 u37 37) 39),(R u39 (R Z1999 u37 37) 39)⟩,⟨(R Z2839 u103 103),Z6618,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z3983 u8 8) u72 72),(R Z7346 u108 108),(R u76 Z488 76)⟩,⟨Z1401,(R (R Z4807 u8 8) u72 72),Z1401,Z1401⟩,⟨(R Z2239 u108 108),Z6113,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3023,Z6775,Z3023,Z3023⟩⟩,⟨⟨(R u80 Z807 80),Z4229,Z7535,(R u80 Z807 80)⟩,⟨(R u29 Z1510 29),Z5105,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2411 109),Z6270,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3183,Z6879,Z3183,Z3183⟩⟩,⟨⟨(R u93 Z1083 93),Z4458,Z7648,(R u93 Z1083 93)⟩,⟨(R u39 Z1783 39),Z5593,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2579 49),Z6470,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3464,(R Z7002 u108 108),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3578,Z7082,(R u65 Z24 65)⟩,⟨Z1133,Z4506,Z7693,Z1133⟩,⟨Z1828,Z5699,Z1828,Z1828⟩,⟨(R u120 Z2659 120),Z6512,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R u65 Z227 65),Z3773,Z7243,(R u65 Z227 65)⟩,⟨Z1323,Z4706,(R Z7823 u108 108),Z1323⟩,⟨Z2133,(R Z6004 u108 108),Z2133,Z2133⟩,⟨(R u113 Z2921 113),Z6668,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4010 u8 8) u72 72),(R Z7381 u108 108),(R u76 Z547 76)⟩,⟨(R u20 Z1431 20),(R (R Z4833 u8 8) u72 72),(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨(R u109 Z2313 109),Z6152,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3047,Z6818,Z3047,Z3047⟩⟩,⟨⟨Z908,Z4332,(R Z7571 u108 108),Z908⟩,⟨(R u29 Z1567 29),Z5228,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2498 49),Z6370,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R u64 Z3274 64),(R Z6925 u108 108),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3637,Z7101,(R u1 Z41 1)⟩,⟨Z1155,Z4543,Z7721,Z1155⟩,⟨Z1851,Z5752,Z1851,Z1851⟩,⟨Z2734,Z6548,Z2734,Z2734⟩⟩,⟨⟨Z300,Z3847,(R Z7275 u108 108),Z300⟩,⟨Z1353,(R (R Z4755 u8 8) u72 72),Z1353,Z1353⟩,⟨Z2182,Z6046,Z2182,Z2182⟩,⟨Z2972,Z6719,Z2972,Z2972⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z4040 u8 8) u72 72),Z7502,(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 Z1479 29),(R (R Z4856 u8 8) u72 72),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2330 45),Z6196,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 Z3064 64),(R Z6841 u108 108),(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R Z986 u84 84),Z4375,Z7593,(R Z986 u84 84)⟩,⟨(R Z1627 u16 16),Z5265,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2518 113),Z6410,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3328,Z6963,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z88,Z3684,Z7150,Z88⟩,⟨Z1193,Z4588,(R Z7751 u108 108),Z1193⟩,⟨(R u38 Z1941 38),Z5851,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2802,Z6582,Z2802,Z2802⟩⟩,⟨⟨(R u1 Z420 1),Z3880,Z7324,(R u1 Z420 1)⟩,⟨Z1383,(R (R Z4777 u8 8) u72 72),Z1383,Z1383⟩,⟨Z2210,Z6077,Z2210,Z2210⟩,⟨Z2994,Z6742,Z2994,Z2994⟩⟩,⟨⟨Z722,Z4188,Z7519,Z722⟩,⟨(R u93 Z1498 93),(R (R Z4892 u8 8) u72 72),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2382,Z6244,Z2382,Z2382⟩,⟨(R Z3102 u108 108),Z6860,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u20 Z1004 20),Z4419,Z7634,(R u20 Z1004 20)⟩,⟨(R u38 Z1725 38),Z5526,(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨(R u113 Z2552 113),Z6440,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3427,Z6983,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3730,Z7209,(R u65 Z126 65)⟩,⟨(R (R Z1248 u72 72) u84 84),Z4675,(R Z7780 u108 108),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2030,Z5968,Z2030,Z2030⟩,⟨(R u120 Z2872 120),(R Z6630 u108 108),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z3992 u8 8) u72 72),(R Z7355 u108 108),(R u76 Z498 76)⟩,⟨Z1407,(R (R Z4812 u8 8) u72 72),Z1407,Z1407⟩,⟨Z2244,Z6120,Z2244,Z2244⟩,⟨Z3028,Z6796,Z3028,Z3028⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4236,Z7541,(R u80 (R u76 Z815 76) 80)⟩,⟨(R u93 Z1530 93),Z5114,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2424 109),Z6280,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3207 u128 128),Z6891,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z1096,Z4463,Z7654,Z1096⟩,⟨Z1811,Z5612,Z1811,Z1811⟩,⟨(R u49 Z2589 49),Z6478,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3496,(R Z7009 u108 108),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3595,Z7086,(R u65 Z28 65)⟩,⟨Z1138,Z4512,Z7699,Z1138⟩,⟨Z1832,Z5710,Z1832,Z1832⟩,⟨(R u120 Z2666 120),Z6520,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z255,Z3797,Z7251,Z255⟩,⟨Z1329,Z4723,Z7835,Z1329⟩,⟨Z2150,Z6012,Z2150,Z2150⟩,⟨(R u113 Z2934 113),Z6680,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z555,(R (R Z4024 u8 8) u72 72),Z7395,Z555⟩,⟨(R u76 Z1445 76),(R (R Z4838 u8 8) u72 72),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2317 109),Z6160,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3051,(R Z6822 u108 108),Z3051,Z3051⟩⟩,⟨⟨(R Z931 u84 84),Z4350,Z7576,(R Z931 u84 84)⟩,⟨(R u93 Z1581 93),Z5240,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2506 113),Z6380,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u64 Z3283 64),Z6948,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3644,Z7113,(R u1 Z45 1)⟩,⟨Z1167,Z4548,Z7735,Z1167⟩,⟨Z1860,Z5773,Z1860,Z1860⟩,⟨(R u38 Z2753 38),Z6556,(R u38 Z2753 38),(R u38 Z2753 38)⟩⟩,⟨⟨(R u39 Z318 39),Z3854,Z7307,(R u39 Z318 39)⟩,⟨Z1357,(R (R Z4761 u8 8) u72 72),Z1357,Z1357⟩,⟨(R Z2186 u108 108),Z6056,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2978,Z6725,Z2978,Z2978⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4046 u8 8) u72 72),Z7506,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1486 93),(R (R Z4862 u8 8) u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 (R u38 Z2334 38) 45),Z6204,(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,⟨Z3068,Z6845,Z3068,Z3068⟩⟩,⟨⟨(R u20 Z992 20),Z4395,(R Z7605 u108 108),(R u20 Z992 20)⟩,⟨(R u80 Z1646 80),Z5296,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2523 49),Z6416,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3339,Z6967,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3710,Z7163,(R u1 Z92 1)⟩,⟨Z1198,Z4652,Z7760,Z1198⟩,⟨(R u38 (R Z1947 u37 37) 38),Z5861,(R u38 (R Z1947 u37 37) 38),(R u38 (R Z1947 u37 37) 38)⟩,⟨(R u39 Z2807 39),Z6596,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z455,Z3885,Z7332,Z455⟩,⟨Z1388,(R (R Z4782 u8 8) u72 72),Z1388,Z1388⟩,⟨Z2229,Z6082,Z2229,Z2229⟩,⟨Z2998,Z6754,Z2998,Z2998⟩⟩,⟨⟨(R Z746 u16 16),Z4199,(R Z7524 u108 108),(R Z746 u16 16)⟩,⟨(R u29 Z1502 29),(R (R Z4897 u8 8) u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2386 45),Z6252,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6865 u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u20 Z1008 20),Z4426,Z7638,(R u20 Z1008 20)⟩,⟨(R Z1759 u102 102),Z5540,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2556 113),Z6454,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3452,Z6987,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3737,Z7219,(R u65 Z130 65)⟩,⟨(R u29 Z1261 29),Z4684,Z7788,(R u29 Z1261 29)⟩,⟨(R u38 Z2041 38),Z5980,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u120 Z2879 120),(R Z6638 u108 108),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z510,(R (R Z3998 u8 8) u72 72),Z7360,Z510⟩,⟨Z1411,(R (R Z4816 u8 8) u72 72),Z1411,Z1411⟩,⟨Z2250,Z6128,Z2250,Z2250⟩,⟨Z3032,Z6800,Z3032,Z3032⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4248,(R Z7546 u108 108),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u93 Z1534 93),Z5146,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u64 Z2441 64),Z6288,(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨(R u64 Z3216 64),Z6903,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z1108,Z4470,(R Z7667 u108 108),Z1108⟩,⟨Z1815,Z5640,Z1815,Z1815⟩,⟨(R u113 Z2603 113),Z6486,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3527,(R Z7019 u108 108),Z3527,Z3527⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38242 ok38242)
