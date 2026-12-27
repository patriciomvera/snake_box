import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s29336 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3260781) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825606695) (lf 7527136356769936703512) (lf 3825606695) (lf 3825606695)) (node (lf 565315) (lf 10403102742) (lf 565315) (lf 565315)) (node (lf 1597603) (lf 127556637229126) (lf 1597603) (lf 1597603))) (node (node (lf 900803498022609030) (lf 963857187447791646) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 61026049777679) (lf 9371954882630858309662) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679437) (lf 6789068426640514777096) (lf 1679437) (lf 1679437)) (node (lf 131407344877742) (lf 936856483223175236) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 97316511015049) (lf 954868685058244672) (lf 97316511015049) (lf 97316511015049)) (node (lf 93091568025196665124454420) (lf 7527091336166825705524) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8929188018558074372242) (lf 666609719254876172) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 115457138711704186634616894)) (node (node (lf 31337759301641) (lf 7527055287578597376016) (lf 31337759301641) (lf 31337759301641)) (node (lf 516139) (lf 123158187999296) (lf 516139) (lf 516139)) (node (lf 1810587) (lf 90170020102166) (lf 1810587) (lf 1810587)) (lf 3375413))) (node (node (node (lf 1089541) (lf 3441023) (lf 1089541) (lf 1089541)) (node (lf 10920724719606016802824) (lf 8265105198911463276568) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 7822338331541218279556) (lf 1269888) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676901) (lf 135255903092846) (lf 15906676901) (lf 15906676901))) (node (node (lf 5167751181) (lf 918828892922937388) (lf 5167751181) (lf 5167751181)) (node (lf 7010555477762724118670) (lf 7084369473998944649260) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 121510062301381) (lf 108860778528776) (lf 121510062301381) (lf 121510062301381)) (lf 13724904574675183108148)) (node (node (lf 12013723795) (lf 13691805772) (lf 12013723795) (lf 12013723795)) (node (lf 31339772698647) (lf 7822338320538517733428) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470204565) (lf 936825696897597452) (lf 134704470204565) (lf 134704470204565)) (lf 3326211)) (node (node (lf 156134677839884) (lf 7527172381168909221904) (lf 156134677839884) (lf 156134677839884)) (node (lf 4362575925) (lf 117661971955796) (lf 4362575925) (lf 4362575925)) (node (lf 1843421) (lf 8560172038198548529174) (lf 1843421) (lf 1843421)) (lf 3473729))) (node (node (node (lf 11074117765) (lf 878288798956634136) (lf 11074117765) (lf 11074117765)) (node (lf 59926672416781) (lf 95668115193886) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535120453641) (lf 1071947981182058534) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911015) (lf 8560081975002093977638) (lf 16040911015) (lf 16040911015))) (node (node (lf 2080514063) (lf 954870335063883822) (lf 2080514063) (lf 2080514063)) (node (lf 4362477585) (lf 7896161321232462676012) (lf 4362477585) (lf 4362477585)) (node (lf 7449747471) (lf 8560036922513145774088) (lf 7449747471) (lf 7449747471)) (lf 17114783987)) (node (node (lf 954846693886673028) (lf 15033720928) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 7010591510958326464662) (lf 8265006136212335362102) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164759) (lf 82473304375316) (lf 135804116164759) (lf 135804116164759)) (lf 3277077)) (node (node (lf 303139) (lf 8264852997332330070040) (lf 303139) (lf 303139)) (node (lf 8523358271) (lf 828747552714588168) (lf 8523358271) (lf 8523358271)) (node (lf 15101321375) (lf 101166210285606) (lf 15101321375) (lf 15101321375)) (lf 3539279))) (node (node (node (lf 11208417415) (lf 963853888912908312) (lf 11208417415) (lf 11208417415)) (node (lf 130304812884133) (lf 8265006123018195828766) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027399365) (lf 1062957274601717828) (lf 14027399365) (lf 14027399365)) (node (lf 13429720636300764741676) (lf 891809491833110576) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 783713206245908614) (lf 12080144436) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12148170899) (lf 7822284274044454305838) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395977) (lf 8781532959386884407304) (lf 53331750395977) (lf 53331750395977)) (lf 2007273)) (node (node (lf 118208171548823) (lf 6346391609265000529936) (lf 118208171548823) (lf 118208171548823)) (node (lf 4362543129) (lf 9371954895824997842998) (lf 4362543129) (lf 4362543129)) (node (lf 1745049) (lf 9933160468) (lf 1745049) (lf 1745049)) (lf 3522847)) (node (node (lf 1026915284114751620) (lf 9371729699350954491928) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 17114325151) (lf 891797947766325260) (lf 17114325151) (lf 17114325151)) (node (lf 827427) (lf 107764488110136) (lf 827427) (lf 827427)) (lf 3539291)))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (node (lf 7046897703) (lf 105563317338136) (lf 7046897703) (lf 7046897703)) (node (lf 1614019) (lf 11812429872) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 13288603718) (lf 7852630117) (lf 7852630117))) (node (node (lf 9597722763) (lf 10603749406) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943849737030778894) (lf 7527055302971760164908) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 59928820162629) (lf 8559955857719852957704) (lf 59928820162629) (lf 59928820162629)) (node (lf 1990771) (lf 9076870055333542608976) (lf 1990771) (lf 1990771))) (node (node (lf 114908697043081) (lf 13087801408) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702322573477) (lf 100067638165556) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327135043605) (lf 96766418878476) (lf 64327135043605) (lf 64327135043605)) (lf 140204243271870)) (node (node (lf 1261038683667218440) (lf 7084360451406527102992) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1564861) (lf 116561655005256) (lf 1564861) (lf 1564861)) (node (lf 1728667) (lf 107762206408726) (lf 1728667) (lf 1728667)) (lf 3359031))) (node (node (node (lf 4630585349) (lf 878285499884830736) (lf 4630585349) (lf 4630585349)) (node (lf 11745468587) (lf 139648178307096) (lf 11745468587) (lf 11745468587)) (node (lf 1630279) (lf 828752501791981604) (lf 1630279) (lf 1630279)) (node (lf 9003074085041038983332) (lf 6789149506826970382372) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 95117487743109) (lf 954870334929666092) (lf 95117487743109) (lf 95117487743109)) (node (lf 8781505959783715618958) (lf 9371765739143089799212) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121509793800333) (lf 130851011411976) (lf 121509793800333) (lf 121509793800333)) (lf 16443662517)) (node (node (lf 5704425491) (lf 1008922875703066708) (lf 5704425491) (lf 5704425491)) (node (lf 93694038668630720082395158) (lf 8265096207105371308084) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426781003799) (lf 91268994875406) (lf 65426781003799) (lf 65426781003799)) (lf 3514795)) (node (node (lf 1279072875734794252) (lf 9371864802941729341456) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 499765) (lf 139652204838996) (lf 499765) (lf 499765)) (node (lf 1826911) (lf 91270471270436) (lf 1826911) (lf 1826911)) (lf 3195205))) (node (node (node (lf 13221798021) (lf 878297595049787416) (lf 13221798021) (lf 13221798021)) (node (lf 90673421184014633310388236) (lf 7896017198347805163550) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57729259970569) (lf 1044931880975925296) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258185) (lf 8560118003799113007142) (lf 7047258185) (lf 7047258185))) (node (node (lf 2080497671) (lf 819754099167117364) (lf 2080497671) (lf 2080497671)) (node (lf 106114751783057) (lf 9371909854331165917228) (lf 106114751783057) (lf 106114751783057)) (node (lf 12322920488879407054918) (lf 7305703361494888349704) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 17114783959)) (node (node (lf 954862087250813060) (lf 17046683715) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9076653869361651826838) (lf 109963377180726) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14430150857) (lf 7305586274501646270484) (lf 14430150857) (lf 14430150857)) (lf 3424537)) (node (node (lf 1368227) (lf 6715389545532692463640) (lf 1368227) (lf 1368227)) (node (lf 4228243487) (lf 1044920334828765192) (lf 4228243487) (lf 4228243487)) (node (lf 1144037465621446814) (lf 130853024677926) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3424597))) (node (node (node (lf 1677860873) (lf 13087473688) (lf 1677860873) (lf 1677860873)) (node (lf 8707655931444491223180) (lf 7896107270340352737310) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13490495625) (lf 108860242092102) (lf 13490495625) (lf 13490495625)) (node (lf 15906676909) (lf 8560172056890246201400) (lf 15906676909) (lf 15906676909))) (node (node (lf 26939175854093) (lf 900819985864613942) (lf 26939175854093) (lf 26939175854093)) (node (lf 8929043885775664726162) (lf 7527172397661583638574) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912724066449) (lf 891787501600555016) (lf 114912724066449) (lf 114912724066449)) (lf 135256306679992)) (node (node (lf 100615985488007) (lf 9371657637358869921808) (lf 100615985488007) (lf 100615985488007)) (node (lf 106115288719513) (lf 7822338327135587500096) (lf 106115288719513) (lf 106115288719513)) (node (lf 1008923978503880856) (lf 7305739396888977145876) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 3457321)) (node (node (lf 3691372583) (lf 7527082313574408159256) (lf 3691372583) (lf 3691372583)) (node (lf 11806492703664705601592) (lf 1071941932861472780) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990885) (lf 129754720993336) (lf 1990885) (lf 1990885)) (lf 3440993)))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 7046832165) (lf 8265042148516679974936) (lf 7046832165) (lf 7046832165)) (node (lf 1613893) (lf 13288824902) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 135253889826896) (lf 7852564517) (lf 7852564517))) (node (node (lf 7453250302387237781643) (lf 783720904101576748) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015240155303) (lf 6715425585324827770924) (lf 105015240155303) (lf 105015240155303)) (node (lf 100344827939109294114947140) (lf 7305586267904576503816) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16577896691)) (node (node (lf 936828446616682632) (lf 954873085252239432) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 6936804533563976614036) (lf 7822284277342989189172) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726246480931749908) (lf 127552744914956) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 70927023611969)) (node (node (lf 10268893321) (lf 9371756716550672252944) (lf 10268893321) (lf 10268893321)) (node (lf 1564851) (lf 7896161338824648720460) (lf 1564851) (lf 1564851)) (node (lf 6510321749) (lf 130851950936086) (lf 6510321749) (lf 6510321749)) (lf 3391803))) (node (node (node (lf 2483200005) (lf 900809545336029200) (lf 2483200005) (lf 2483200005)) (node (lf 15772016811) (lf 7895981169550786134046) (lf 15772016811) (lf 15772016811)) (node (lf 1035937878814244998) (lf 1062939682415673380) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047274535) (lf 792723702961012772) (lf 7047274535) (lf 7047274535))) (node (node (lf 774698310208405636) (lf 11543273516) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 35737416622125) (lf 105564659515436) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707800064226900869260) (lf 6125057697579801018376) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2007221)) (node (node (lf 3556941829) (lf 1144030864524427348) (lf 3556941829) (lf 3556941829)) (node (lf 101717107957927) (lf 117659824472116) (lf 101717107957927) (lf 101717107957927)) (node (lf 12618104422856248672278) (lf 108861181181966) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3211529)) (node (node (lf 1288081174635470870) (lf 123154966773776) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1581245) (lf 85221278965768) (lf 1581245) (lf 1581245)) (node (lf 6510338079) (lf 108862657576996) (lf 6510338079) (lf 6510338079)) (lf 3375433))) (node (node (node (lf 1543626759) (lf 819738699561877528) (lf 1543626759) (lf 1543626759)) (node (lf 97318390292645) (lf 7379517371482252951582) (lf 97318390292645) (lf 97318390292645)) (node (lf 13490512069) (lf 891813891691561016) (lf 13490512069) (lf 13490512069)) (node (lf 7449976939) (lf 7305739412282139934768) (lf 7449976939) (lf 7449976939))) (node (node (lf 96216999387271) (lf 918833290969448500) (lf 96216999387271) (lf 96216999387271)) (node (lf 97318457409680) (lf 98967723868206) (lf 97318457409680) (lf 97318457409680)) (node (lf 12322920488879407022094) (lf 7231952413996934955016) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 16577650871)) (node (node (lf 47832447000599) (lf 6420151563962208682000) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825655861) (lf 9371864823832450269238) (lf 3825655861) (lf 3825655861)) (node (lf 1843415) (lf 96766955749396) (lf 1843415) (lf 1843415)) (lf 3473693)) (node (node (lf 3557138469) (lf 94568200896536) (lf 3557138469) (lf 3557138469)) (node (lf 12953575599) (lf 698139315498287116) (lf 12953575599) (lf 12953575599)) (node (lf 1585337444088922204) (lf 107763951239216) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3424599))) (node (node (node (lf 79791760533807327459983364) (lf 878296495940796446) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1433647) (lf 112160789856286) (lf 1433647) (lf 1433647)) (node (lf 128107132035209) (lf 1062977065811017832) (lf 128107132035209) (lf 128107132035209)) (node (lf 1957999) (lf 8560181064089500958776) (lf 1957999) (lf 1957999))) (node (node (lf 44531361882121) (lf 963870381587324982) (lf 44531361882121) (lf 44531361882121)) (node (lf 64324987412517) (lf 7896161322331974303790) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912656949392) (lf 78074720927756) (lf 114912656949392) (lf 114912656949392)) (lf 16376496316)) (node (node (lf 7895918115861830975622) (lf 7379472327789397770256) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953526453) (lf 9371864829330008408128) (lf 12953526453) (lf 12953526453)) (node (lf 1007709) (lf 7674728321559367811092) (lf 1007709) (lf 1007709)) (lf 3506477)) (node (node (lf 1035927981531652258) (lf 7084369463003828371480) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 106115691389105) (lf 747682759824424974) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990887) (lf 108864805060676) (lf 1990887) (lf 1990887)) (lf 3539297)))) (node (node (node (node (lf 1597579) (lf 3416479) (lf 1597579) (lf 1597579)) (node (lf 3825606665) (lf 112160387203096) (lf 3825606665) (lf 3825606665)) (node (lf 97926681115941660810297348) (lf 15838961772) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 135255500439656) (lf 15638241477) (lf 15638241477))) (node (node (lf 3020038157) (lf 878300894926897196) (lf 3020038157) (lf 3020038157)) (node (lf 131403384971431) (lf 7822230229749414133804) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306155323595) (lf 91268592222216) (lf 130306155323595) (lf 130306155323595)) (lf 16577880243)) (node (node (lf 1543675923) (lf 1144024269602144328) (lf 1543675923) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 9371810779537410097204) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16443482325) (lf 9396289548) (lf 16443482325) (lf 16443482325)) (lf 3219847)) (node (node (lf 828746454143238280) (lf 7527136352371890192400) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1466523) (lf 117661435084876) (lf 1466523) (lf 1466523)) (node (lf 761941) (lf 7305739397988488773654) (lf 761941) (lf 761941)) (lf 3350935))) (node (node (node (lf 10000343173) (lf 963877532305375248) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131661) (lf 6715398556030482104350) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535120453701) (lf 828753601303609382) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257863) (lf 1044925282094219300) (lf 15638257863) (lf 15638257863))) (node (node (lf 918828891447050372) (lf 819750800632234030) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 35737416622097) (lf 7896125292435443646508) (lf 35737416622097) (lf 35737416622097)) (node (lf 5436432455) (lf 6494001586253917896712) (lf 5436432455) (lf 5436432455)) (lf 2023543)) (node (node (lf 99516071190675) (lf 14362632278) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802102669479) (lf 7379562420672666271798) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967038151) (lf 135249460641806) (lf 14967038151) (lf 14967038151)) (lf 3408145)) (node (node (lf 999886538786652302) (lf 6641539518842936737816) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564735) (lf 10402988040) (lf 1564735) (lf 1564735)) (node (lf 1040479) (lf 130852890460196) (lf 1040479) (lf 1040479)) (lf 3457357))) (node (node (node (lf 13355786375) (lf 900803493190197272) (lf 13355786375) (lf 13355786375)) (node (lf 97318390243469) (lf 8264961087021922041886) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455614601) (lf 891820488761327684) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943819) (lf 7674728336952530599984) (lf 16040943819) (lf 16040943819))) (node (node (lf 6420178585566483398790) (lf 963877534721294388) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1466419) (lf 7896026214343152943150) (lf 1466419) (lf 1466419)) (node (lf 5436448785) (lf 828737106817253384) (lf 5436448785) (lf 5436448785)) (lf 16577896633)) (node (node (lf 87421443301523) (lf 7526956208386795044880) (lf 87421443301523) (lf 87421443301523)) (node (lf 3825655833) (lf 8265105215404137693238) (lf 3825655833) (lf 3825655833)) (node (lf 1843413) (lf 114359142055956) (lf 1843413) (lf 1843413)) (lf 3408159)) (node (node (lf 125906229502117) (lf 7084333434206809341976) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292319) (lf 747682759690207244) (lf 12819292319) (lf 12819292319)) (node (lf 15101321425) (lf 129754184122416) (lf 15101321425) (lf 15101321425)) (lf 3359067))) (node (node (node (lf 684626317392527492) (lf 878301993499017246) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 61026184060967) (lf 8265105202209998159902) (lf 61026184060967) (lf 61026184060967)) (node (lf 630859) (lf 6789032397843495747592) (lf 630859) (lf 630859)) (node (lf 140203773485231) (lf 7674737355146901635140) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10035389090457605734408) (lf 13087719478) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 64324987297813) (lf 117659421818926) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728595) (lf 6493920523659648335884) (lf 1728595) (lf 1728595)) (lf 2089087)) (node (node (lf 7896026205551422750854) (lf 9371720687753653223440) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516157) (lf 9371900858127027437632) (lf 516157) (lf 516157)) (node (lf 12765696389844770111562) (lf 7674737328758622568468) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 3457327)) (node (node (lf 3288653861) (lf 7896026202248525037592) (lf 3288653861) (lf 3288653861)) (node (lf 106115624304824) (lf 1044920335231418382) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925315) (lf 130855037943876) (lf 1925315) (lf 1925315)) (lf 3211625))))) (node (node (node (node (node (lf 1106053) (lf 3309933) (lf 1106053) (lf 1106053)) (node (lf 3288653833) (lf 7822284261949826400280) (lf 3288653833) (lf 3288653833)) (node (lf 581699) (lf 738675561106538518) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 129755660517446) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 900803498022609028) (lf 963877533244899358) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 91276186993368266130636814) (lf 139648580960286) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 44535388921925) (lf 7231790284410349322248) (lf 44535388921925) (lf 44535388921925)) (node (lf 139654017663150) (lf 8560226107782356140102) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 114908697059465) (lf 954870336271843392) (lf 114908697059465) (lf 114908697059465)) (node (lf 93091568025198314593222676) (lf 7822239241346715402292) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1744981) (lf 82472767504396) (lf 1744981) (lf 1744981)) (lf 115457138711704186097745982)) (node (node (lf 31337759285257) (lf 95667175669776) (lf 31337759285257) (lf 31337759285257)) (node (lf 1007679) (lf 9371954901322555981888) (lf 1007679) (lf 1007679)) (node (lf 1827027) (lf 91269531746326) (lf 1827027) (lf 1827027)) (lf 3391797))) (node (node (node (lf 872488965) (lf 3473791) (lf 872488965) (lf 872488965)) (node (lf 10920940896786848202788) (lf 117657945423896) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 8412634141899923931268) (lf 1048699) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 15972958318) (lf 16443547845) (lf 16443547845))) (node (node (lf 81000834017446539126980612) (lf 918841537910636588) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8781505959783715651750) (lf 7822239236948668891180) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306155323589) (lf 114358336749576) (lf 130306155323589) (lf 130306155323589)) (lf 13724904574675183108148)) (node (node (lf 14161207443) (lf 1144026466477916236) (lf 14161207443) (lf 14161207443)) (node (lf 65424767508503) (lf 7896125296833490157620) (lf 65424767508503) (lf 65424767508503)) (node (lf 9003002017000365523092) (lf 6051198666989325418510) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3350935)) (node (node (lf 156136825323532) (lf 109960827043856) (lf 156136825323532) (lf 156136825323532)) (node (lf 4362575917) (lf 9371909876321398472788) (lf 4362575917) (lf 4362575917)) (node (lf 14832804045) (lf 7674737329858134196246) (lf 14832804045) (lf 14832804045)) (lf 3506497))) (node (node (node (lf 13221601413) (lf 774708756306296856) (lf 13221601413) (lf 13221601413)) (node (lf 59926403915789) (lf 9371729702649489375262) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259986953) (lf 828759098861748272) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781959) (lf 792724802472640550) (lf 16577781959) (lf 16577781959))) (node (node (lf 3154255887) (lf 11678277678) (lf 3154255887) (lf 3154255887)) (node (lf 11215908654132681342992) (lf 116559775957036) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449698375) (lf 747672313524437000) (lf 7449698375) (lf 7449698375)) (lf 16577880279)) (node (node (lf 954862087250813074) (lf 15033172035) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 9076653869361651925158) (lf 105565330604086) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116066455) (lf 6124994653782087483412) (lf 135804116066455) (lf 135804116066455)) (lf 3277079)) (node (node (lf 352291) (lf 86871619387416) (lf 352291) (lf 352291)) (node (lf 4228309039) (lf 882790748243132424) (lf 4228309039) (lf 4228309039)) (node (lf 17114587351) (lf 107763280150566) (lf 17114587351) (lf 17114587351)) (lf 3342675))) (node (node (node (lf 13355901063) (lf 963877532842246168) (lf 13355901063) (lf 13355901063)) (node (lf 130303739076749) (lf 105563719991326) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107132035269) (lf 1071964473856475204) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726093) (lf 1044931879163985968) (lf 15906726093) (lf 15906726093))) (node (node (lf 783713206178758790) (lf 13087703092) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16308936883) (lf 7896071250339426730030) (lf 16308936883) (lf 16308936883)) (node (lf 44535388905489) (lf 882780302345797640) (lf 44535388905489) (lf 44535388905489)) (lf 16443580601)) (node (node (lf 100615582834823) (lf 7084261372214724771856) (lf 100615582834823) (lf 100615582834823)) (node (lf 106115288719541) (lf 139650191573046) (lf 106115288719541) (lf 106115288719541)) (node (lf 1843401) (lf 7231916391796985692180) (lf 1843401) (lf 1843401)) (lf 3260709)) (node (node (lf 1026919682161262724) (lf 6715425574329711493144) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1581121) (lf 936833944040112140) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 108863999754296) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 3277173) (lf 1597573) (lf 1597573)) (node (lf 7046750217) (lf 9371810764144247308312) (lf 7046750217) (lf 7046750217)) (node (lf 1630403) (lf 11812167728) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 127557308317776) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624254603) (lf 13087522846) (lf 13624254603) (lf 13624254603)) (node (lf 97318524510375) (lf 7895990184446622285868) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535388872717) (lf 9002677715489687502856) (lf 44535388872717) (lf 44535388872717)) (lf 7986913395)) (node (node (lf 114910844559501) (lf 1144019866924638272) (lf 114910844559501) (lf 114910844559501)) (node (lf 103916265447589) (lf 9371765743541136310324) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308438262509879364) (lf 101164465455116) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 140204243140798)) (node (node (lf 1261038683667202056) (lf 7527082309176361648144) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1548467) (lf 117661166649416) (lf 1548467) (lf 1548467)) (node (lf 1663131) (lf 108861718052886) (lf 1663131) (lf 1663131)) (lf 3424567))) (node (node (node (lf 1409392645) (lf 878288798419763216) (lf 1409392645) (lf 1409392645)) (node (lf 11611234443) (lf 6641602572536254922782) (lf 11611234443) (lf 11611234443)) (node (lf 5839069255) (lf 882795697320525860) (lf 5839069255) (lf 5839069255)) (node (lf 7449944167) (lf 8560036937906308562980) (lf 7449944167) (lf 7449944167))) (node (node (lf 112709673787525) (lf 1008900885470511148) (lf 112709673787525) (lf 112709673787525)) (node (lf 8781505959233624260750) (lf 7527136367765052981292) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886822541) (lf 134149546344456) (lf 130305886822541) (lf 130305886822541)) (lf 16443662517)) (node (node (lf 3556974613) (lf 14228414548) (lf 3556974613) (lf 3556974613)) (node (lf 93696104730989123407855654) (lf 116560312827956) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426780905495) (lf 96766553096206) (lf 65426780905495) (lf 65426780905495)) (lf 3547567)) (node (node (lf 1302559) (lf 116557896908816) (lf 1302559) (lf 1302559)) (node (lf 499757) (lf 123159664394326) (lf 499757) (lf 499757)) (node (lf 6510338135) (lf 96768029491236) (lf 6510338135) (lf 6510338135)) (lf 3227973))) (node (node (node (lf 7231862348606289805445) (lf 810737553325326360) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 90673421238059478307651596) (lf 98966650126366) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729796874249) (lf 1062946279485440048) (lf 57729796874249) (lf 57729796874249)) (node (lf 1621353597059760200) (lf 1044926381605847078) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 3154370575) (lf 878301994975412276) (lf 3154370575) (lf 3154370575)) (node (lf 106114751766673) (lf 123156845821996) (lf 106114751766673) (lf 106114751766673)) (node (lf 12322848423588385046542) (lf 7674638242969750470664) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 17114783927)) (node (node (lf 1237015) (lf 17047249022) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 7822338321638029361206) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761493) (lf 7674521155976508391444) (lf 1761493) (lf 1761493)) (lf 3375389)) (node (node (lf 1400995) (lf 7527046284777389129752) (lf 1400995) (lf 1400995)) (node (lf 8523341871) (lf 1062934733338279944) (lf 8523341871) (lf 8523341871)) (node (lf 1843297) (lf 135251071254566) (lf 1843297) (lf 1843297)) (lf 3539285))) (node (node (node (lf 40133852274697) (lf 1143997876692082712) (lf 40133852274697) (lf 40133852274697)) (node (lf 8707709976289488486540) (lf 109961766567966) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128106595131529) (lf 1044949473161969744) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307497500845) (lf 9076680890955053170744) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 44531361898509) (lf 918834390481076278) (lf 44531361898509) (lf 44531361898509)) (node (lf 1482805) (lf 109962840309806) (lf 1482805) (lf 1482805)) (node (lf 123709085556881) (lf 8560226073697495678984) (lf 123709085556881) (lf 123709085556881)) (lf 1040507)) (node (node (lf 118208171532423) (lf 6420241635954756255760) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953526455) (lf 7896125303430559924288) (lf 12953526455) (lf 12953526455)) (node (lf 778333) (lf 7674674278363839266836) (lf 778333) (lf 778333)) (lf 3375405)) (node (node (lf 100617059360903) (lf 7896017195049270280216) (lf 100617059360903) (lf 100617059360903)) (node (lf 11806492703664705601584) (lf 1098963530625744908) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1876163) (lf 130854232637496) (lf 1876163) (lf 1876163)) (lf 3473761)))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (node (lf 3825508361) (lf 109961363914776) (lf 3825508361) (lf 3825508361)) (node (lf 46734412161093) (lf 13959913552) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778560549) (lf 13959692368) (lf 6778560549) (lf 6778560549))) (node (node (lf 1155085) (lf 878297596391964716) (lf 1155085) (lf 1155085)) (node (lf 97318524477583) (lf 7084360466799689891884) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344237589254090412032012) (lf 7674521149379438624776) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16443662547)) (node (node (lf 936845489248256140) (lf 963880282359513160) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 9002857885867424759972) (lf 7896071253637961613364) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308438262509764628) (lf 129751768203276) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3162371)) (node (node (lf 12416393367) (lf 7084369458605781860368) (lf 12416393367) (lf 12416393367)) (node (lf 1564843) (lf 8265096220299510841420) (lf 1564843) (lf 1564843)) (node (lf 6510321741) (lf 135249997512726) (lf 6510321741) (lf 6510321741)) (lf 3473723))) (node (node (node (lf 4630683653) (lf 900827137522073616) (lf 4630683653) (lf 4630683653)) (node (lf 8633859947400709554314) (lf 94568603549726) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8486466154191170060422) (lf 1071946881670430756) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927751) (lf 8560118002699601379364) (lf 7449927751) (lf 7449927751))) (node (node (lf 918813498284261508) (lf 13087637548) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26941189365777) (lf 9371810775139363586092) (lf 26941189365777) (lf 26941189365777)) (node (lf 8707854109071898132620) (lf 6789140484234552836104) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16443547829)) (node (node (lf 5704425477) (lf 1144030862041055299) (lf 5704425477) (lf 5704425477)) (node (lf 101717107957911) (lf 9371909858729212428340) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038389123694614) (lf 114358739402766) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3178765)) (node (node (lf 1288081174635470862) (lf 139647641436176) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 12685058221) (lf 108862054031430) (lf 12685058221) (lf 12685058221)) (node (lf 778327) (lf 114360215797796) (lf 778327) (lf 778327)) (lf 3375437))) (node (node (node (lf 9597689991) (lf 878301993096364056) (lf 9597689991) (lf 9597689991)) (node (lf 130304007577771) (lf 7527091324072197799966) (lf 130304007577771) (lf 130304007577771)) (node (lf 128106595147973) (lf 936849887965347896) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040960235) (lf 8560118009296671146032) (lf 16040960235) (lf 16040960235))) (node (node (lf 96217938927759) (lf 954862087988478004) (lf 96217938927759) (lf 96217938927759)) (node (lf 864788446912544912) (lf 7084369475098456277038) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1712209) (lf 7305739390291907379208) (lf 1712209) (lf 1712209)) (lf 140204310192311)) (node (node (lf 47830836371475) (lf 6641512492847125954576) (lf 47830836371475) (lf 47830836371475)) (node (lf 31339772813337) (lf 7896161326730020814902) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101255833) (lf 101165002326036) (lf 15101255833) (lf 15101255833)) (lf 3490077)) (node (node (lf 6778429477) (lf 9371720692151699734552) (lf 6778429477) (lf 6778429477)) (node (lf 12953575583) (lf 666609718919331852) (lf 12953575583) (lf 12953575583)) (node (lf 12987084341976450695248) (lf 108863462883376) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3473751))) (node (node (node (lf 84122371432581) (lf 810737553727979550) (lf 84122371432581) (lf 84122371432581)) (node (lf 26941189349415) (lf 8265096195010743402526) (lf 26941189349415) (lf 26941189349415)) (node (lf 15638012041) (lf 1071984265065775208) (lf 15638012041) (lf 15638012041)) (node (lf 69826438324271) (lf 891813889879621688) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 44533509398541) (lf 963877534855512118) (lf 44533509398541) (lf 44533509398541)) (node (lf 31339638464533) (lf 8265096203806836424750) (lf 31339638464533) (lf 31339638464533)) (node (lf 123159329734800) (lf 6051171644292049518604) (lf 123159329734800) (lf 123159329734800)) (lf 16376365244)) (node (node (lf 7896026205551489900690) (lf 7527046280379342618640) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12416622745) (lf 7896161332227578953792) (lf 12416622745) (lf 12416622745)) (node (lf 778323) (lf 8560172037099036901396) (lf 778323) (lf 778323)) (lf 3359023)) (node (node (lf 1035923583015338118) (lf 7379517368183718068248) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 106115557171377) (lf 792718756098211854) (lf 106115557171377) (lf 106115557171377)) (node (lf 1892547) (lf 114362363281476) (lf 1892547) (lf 1892547)) (lf 3162467)))) (node (node (node (node (lf 1335443) (lf 3359103) (lf 1335443) (lf 1335443)) (node (lf 7046897713) (lf 9371864807339775852568) (lf 7046897713) (lf 7046897713)) (node (lf 97926681115943859833552900) (lf 15973179502) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241445) (lf 15570305128) (lf 15638241445) (lf 15638241445))) (node (node (lf 5167521805) (lf 819749701120606252) (lf 5167521805) (lf 5167521805)) (node (lf 131403384971407) (lf 7896017206044386557996) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912724082829) (lf 96766150443016) (lf 114912724082829) (lf 114912724082829)) (lf 1108019665060905138)) (node (node (lf 10134659219) (lf 954875282128011340) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 7822320306140008218676) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443416773) (lf 7305739392490930634764) (lf 16443416773) (lf 16443416773)) (lf 3260675)) (node (node (lf 1302683) (lf 7822284257551779889168) (lf 1302683) (lf 1302683)) (node (lf 1400987) (lf 9371909871923351961676) (lf 1400987) (lf 1400987)) (node (lf 761933) (lf 7674674279463350894614) (lf 761933) (lf 761933)) (lf 3375425))) (node (node (node (lf 11074084997) (lf 10939924496) (lf 11074084997) (lf 11074084997)) (node (lf 24741897609229) (lf 7084333437505344225310) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259987013) (lf 882796796832153638) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 6789194543922755797030) (lf 15638257831) (lf 15638257831))) (node (node (lf 918828891648401540) (lf 878301994572759086) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4362477613) (lf 8265060173910305767468) (lf 4362477613) (lf 4362477613)) (node (lf 5436432399) (lf 6789149491433807593480) (lf 5436432399) (lf 5436432399)) (lf 69826975260759)) (node (node (lf 99516071190661) (lf 14362001475) (lf 99516071190661) (lf 99516071190661)) (node (lf 100617327796375) (lf 7527136373262611120182) (lf 100617327796375) (lf 100617327796375)) (node (lf 16577650887) (lf 9530507278) (lf 16577650887) (lf 16577650887)) (lf 3457297)) (node (node (lf 999903581552459926) (lf 7084261376612771282968) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592311) (lf 738675560167014408) (lf 4362592311) (lf 4362592311)) (node (lf 778271) (lf 135250937036836) (lf 778271) (lf 778271)) (lf 3359055))) (node (node (node (lf 10134610055) (lf 900827138058944536) (lf 10134610055) (lf 10134610055)) (node (lf 130304007577765) (lf 100066161770526) (lf 130304007577765) (lf 130304007577765)) (node (lf 15638012103) (lf 891820486613844036) (lf 15638012103) (lf 15638012103)) (node (lf 16040943787) (lf 8781532981377116962864) (lf 16040943787) (lf 16040943787))) (node (node (lf 711647915559436422) (lf 1008905283517022260) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 3691421747) (lf 100067235512366) (lf 3691421747) (lf 3691421747)) (node (lf 6510223433) (lf 7305793433487435923464) (lf 6510223433) (lf 6510223433)) (lf 2023657)) (node (node (lf 100615582834835) (lf 7822104113566684741648) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362543157) (lf 117659958689846) (lf 4362543157) (lf 4362543157)) (node (lf 15101239449) (lf 127553281785876) (lf 15101239449) (lf 15101239449)) (lf 3440927)) (node (node (lf 125905692565637) (lf 7527055291976643887128) (lf 125905692565637) (lf 125905692565637)) (node (lf 17114325175) (lf 792718755963994124) (lf 17114325175) (lf 17114325175)) (node (lf 15101305041) (lf 130853695766576) (lf 15101305041) (lf 15101305041)) (lf 3391835))) (node (node (node (lf 7379382255801213173892) (lf 900827138461597726) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 61026184060943) (lf 117658348077086) (lf 61026184060943) (lf 61026184060943)) (node (lf 15772262603) (lf 78074452492296) (lf 15772262603) (lf 15772262603)) (node (lf 140203773452463) (lf 8560181070686570725444) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 79724190736521) (lf 1144014371850010678) (lf 79724190736521) (lf 79724190736521)) (node (lf 93089501971846011145191444) (lf 123156980039726) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5839167571) (lf 6789068428839538032652) (lf 5839167571) (lf 5839167571)) (lf 70927023792239)) (node (node (lf 1253401) (lf 6641611572038928285712) (lf 1253401) (lf 1253401)) (node (lf 499755) (lf 8265105220901695832128) (lf 499755) (lf 499755)) (node (lf 1827037) (lf 8560181044298291658772) (lf 1827037) (lf 1827037)) (lf 3506479)) (node (node (lf 3825524773) (lf 8264961083723387158552) (lf 3825524773) (lf 3825524773)) (node (lf 106115624304816) (lf 1071941932995690510) (lf 106115624304816) (lf 106115624304816)) (node (lf 1925283) (lf 135253084520516) (lf 1925283) (lf 1925283)) (lf 3309929))))) (node (node (node (node (node (lf 1138821) (lf 3342701) (lf 1138821) (lf 1138821)) (node (lf 7046832167) (lf 7896071238244798824472) (lf 7046832167) (lf 7046832167)) (node (lf 614467) (lf 11007123492) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 130855172161606) (lf 7852597349) (lf 7852597349))) (node (node (lf 1006739467) (lf 1008913529518686238) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943850287122169894) (lf 6715398563727063498796) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535388921869) (lf 7305577260705321746440) (lf 44535388921869) (lf 44535388921869)) (node (lf 139654017630382) (lf 936857582734803014) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 114910844559503) (lf 12886237248) (lf 114910844559503) (lf 114910844559503)) (node (lf 101716973740197) (lf 7896026217641687826484) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327135158341) (lf 90169349013516) (lf 64327135158341) (lf 64327135158341)) (lf 115457101795695841518534718)) (node (node (lf 1261021641035644936) (lf 9371729694952907980816) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 417835) (lf 139650862661696) (lf 417835) (lf 417835)) (node (lf 1827019) (lf 96767089967126) (lf 1827019) (lf 1827019)) (lf 3424565))) (node (node (node (lf 1409359877) (lf 3506559) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 9371909843336049639448) (lf 1400875) (lf 1400875)) (node (lf 8412670170696942895236) (lf 747687708499165220) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 135256305746036) (lf 16443547813) (lf 16443547813))) (node (node (lf 95117487743115) (lf 954857684640038947) (lf 95117487743115) (lf 95117487743115)) (node (lf 8781442908838841073806) (lf 7896026213243641315372) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912724033677) (lf 127552476479496) (lf 114912724033677) (lf 114912724033677)) (lf 1675403389523623988)) (node (node (lf 1220629) (lf 963886879429279828) (lf 1220629) (lf 1220629)) (node (lf 65424633258007) (lf 112162266251316) (lf 65424633258007) (lf 65424633258007)) (node (lf 1761367) (lf 82472901722126) (lf 1761367) (lf 1761367)) (lf 3449251)) (node (node (lf 156136825651220) (lf 7822338300747308433424) (lf 156136825651220) (lf 156136825651220)) (node (lf 532541) (lf 123159530176596) (lf 532541) (lf 532541)) (node (lf 1810645) (lf 8560226081394077073430) (lf 1810645) (lf 1810645)) (lf 3522881))) (node (node (node (lf 11074183301) (lf 783709901133471768) (lf 11074183301) (lf 11074183301)) (node (lf 90671650296583557193433100) (lf 7379508364282998194206) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57729796874309) (lf 882802294390292528) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781927) (lf 7231952430489609371686) (lf 16577781927) (lf 16577781927))) (node (node (lf 25840603750411) (lf 13087653934) (lf 25840603750411) (lf 25840603750411)) (node (lf 106114751783085) (lf 9371900847131911159852) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449698319) (lf 6789194527430081380360) (lf 7449698319) (lf 7449698319)) (lf 16577880247)) (node (node (lf 7822230218758660702340) (lf 15033983072) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653869361651925142) (lf 9371810780636921724982) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 6493929535256949604372) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3375385)) (node (node (lf 417827) (lf 9371657641756916432920) (lf 417827) (lf 417827)) (node (lf 4228309023) (lf 891797947497889800) (lf 4228309023) (lf 4228309023)) (node (lf 14967038111) (lf 114360350015526) (lf 14967038111) (lf 14967038111)) (lf 3375445))) (node (node (node (lf 13356032135) (lf 10939990040) (lf 13356032135) (lf 13356032135)) (node (lf 6936768500368374268044) (lf 9371810767442782191646) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912455598217) (lf 107760730464324) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726061) (lf 7305793459875714990136) (lf 15906726061) (lf 15906726061))) (node (node (lf 1187857) (lf 1144013272338382900) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 8265006131814288850990) (lf 12282388627) (lf 12282388627)) (node (lf 53331750395921) (lf 7674737322161552801800) (lf 53331750395921) (lf 53331750395921)) (lf 2007225)) (node (node (lf 100615985488019) (lf 7526983229984559317008) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107974297) (lf 7822320312737077985344) (lf 101717107974297) (lf 101717107974297)) (node (lf 1843353) (lf 8781442893991406600212) (lf 1843353) (lf 1843353)) (lf 3309861)) (node (node (lf 8412526040113556504708) (lf 7084360455804573614104) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 70922862534705) (lf 1044920335097200652) (lf 70922862534705) (lf 70922862534705)) (node (lf 1892581) (lf 114361557975096) (lf 1892581) (lf 1892581)) (lf 3375457)))) (node (node (node (node (lf 1138823) (lf 3309941) (lf 1138823) (lf 1138823)) (node (lf 3825606693) (lf 7527172385566955733016) (lf 3825606693) (lf 3825606693)) (node (lf 1663171) (lf 12349300792) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 130855843250256) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476787339) (lf 1144001175226966046) (lf 11476787339) (lf 11476787339)) (node (lf 97318524510351) (lf 95669054717996) (lf 97318524510351) (lf 97318524510351)) (node (lf 59928820162573) (lf 82472499068936) (lf 59928820162573) (lf 59928820162573)) (lf 7986896979)) (node (node (lf 114910844559497) (lf 918844288233209928) (lf 114910844559497) (lf 114910844559497)) (node (lf 101716973625493) (lf 7379562419573154644020) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544200348022960848916) (lf 108861046964236) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 140203706269886)) (node (node (lf 10268893333) (lf 7822230214356251344912) (lf 10268893333) (lf 10268893333)) (node (lf 1548459) (lf 123158724870216) (lf 1548459) (lf 1548459)) (node (lf 999920077649821850) (lf 114359276273686) (lf 999920077649821850) (lf 999920077649821850)) (lf 3506487))) (node (node (node (lf 2483134469) (lf 810737552788455440) (lf 2483134469) (lf 2483134469)) (node (lf 15772000427) (lf 7527046288075924013086) (lf 15772000427) (lf 15772000427)) (node (lf 1035945575462789314) (lf 891802896575283236) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986815079) (lf 747687706687225892) (lf 7986815079) (lf 7986815079))) (node (node (lf 112711552868493) (lf 1008913530458210348) (lf 112711552868493) (lf 112711552868493)) (node (lf 1450033) (lf 7822284272944942678060) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898132676) (lf 135249057988616) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2007269)) (node (node (lf 5704458261) (lf 14227767363) (lf 5704458261) (lf 5704458261)) (node (lf 93696104730989123407855638) (lf 9371900851529957670964) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104422856248672326) (lf 101164599672846) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3383707)) (node (node (lf 1288063580368977934) (lf 9371900831738748370960) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12953559221) (lf 139652339056726) (lf 12953559221) (lf 12953559221)) (node (lf 794719) (lf 101166076067876) (lf 794719) (lf 794719)) (lf 3260741))) (node (node (node (lf 1006706695) (lf 810731500307120152) (lf 1006706695) (lf 1006706695)) (node (lf 90673421238057828838834188) (lf 9371756724247253647390) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12101424440460528091144) (lf 1071953478740197424) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15638241481) (lf 1071947979370119206) (lf 15638241481) (lf 15638241481))) (node (node (lf 87420906365067) (lf 900818892459933748) (lf 87420906365067) (lf 87420906365067)) (node (lf 864788446912544912) (lf 139649520484396) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12322920481182422974478) (lf 8560081958509419560968) (lf 12322920481182422974478) (lf 12322920481182422974478)) (lf 16577781975)) (node (node (lf 30238650343447) (lf 5829855753602429288464) (lf 30238650343447) (lf 30238650343447)) (node (lf 1515577) (lf 7896125297933001785398) (lf 1515577) (lf 1515577)) (node (lf 14430150809) (lf 90169885884436) (lf 14430150809) (lf 14430150809)) (lf 3391773)) (node (node (lf 1466531) (lf 7822194189957278826520) (lf 1466531) (lf 1466531)) (node (lf 8523341855) (lf 1071941932593037320) (lf 8523341855) (lf 8523341855)) (node (lf 12987084341976450695248) (lf 11141120038) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3359063))) (node (node (node (lf 4899086345) (lf 1144021517937393688) (lf 4899086345) (lf 4899086345)) (node (lf 8707709974640019669132) (lf 7822338308443889827870) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15638077641) (lf 1062963871671484496) (lf 15638077641) (lf 15638077641)) (node (lf 15906480301) (lf 882806690624864312) (lf 15906480301) (lf 15906480301))) (node (node (lf 44531361898505) (lf 954863187500105782) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339638579237) (lf 7822338317239982850094) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709085524113) (lf 936823497874341896) (lf 123709085524113) (lf 123709085524113)) (lf 16443613405)) (node (node (lf 118209782210711) (lf 6641602564839673528336) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639129) (lf 8265060184905422045248) (lf 12416639129) (lf 12416639129)) (node (lf 761939) (lf 828743703887020052) (lf 761939) (lf 761939)) (lf 3391789)) (node (node (lf 127005875364007) (lf 98966247473176) (lf 127005875364007) (lf 127005875364007)) (node (lf 11806492703664705568816) (lf 10403037198) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1876131) (lf 135252279214136) (lf 1876131) (lf 1876131)) (lf 3490145)))) (node (node (node (node (lf 1204363) (lf 3187075) (lf 1204363) (lf 1204363)) (node (lf 7046897701) (lf 7822338305145354944536) (lf 7046897701) (lf 7046897701)) (node (lf 97926090784102505085681668) (lf 13959651408) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906709733) (lf 129757942218856) (lf 15906709733) (lf 15906709733))) (node (node (lf 3020005387) (lf 810742494416699427) (lf 3020005387) (lf 3020005387)) (node (lf 131403519221927) (lf 7379508371979579588652) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939109294114947084) (lf 8559964864919107715080) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16443662515)) (node (node (lf 936845489248256136) (lf 963880284506996808) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 9002857885867424759956) (lf 8265006135112823734324) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916741) (lf 130851279847436) (lf 14295916741) (lf 14295916741)) (lf 3187075)) (node (node (lf 10268876937) (lf 100065222246416) (lf 10268876937) (lf 10268876937)) (node (lf 1564827) (lf 116561923440716) (lf 1564827) (lf 1564827)) (node (lf 794717) (lf 10067378198) (lf 794717) (lf 794717)) (lf 3506491))) (node (node (node (lf 4630814725) (lf 954852740864573456) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 9371720695450234617886) (lf 1417261) (lf 1417261)) (node (lf 1035945575395639430) (lf 1107975678689460260) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040927463) (lf 8781478931584518651940) (lf 16040927463) (lf 16040927463))) (node (node (lf 7527046280383705464964) (lf 1144008874291871788) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362477615) (lf 7527172396562072010796) (lf 4362477615) (lf 4362477615)) (node (lf 8707854107422429315212) (lf 8560027915313891016712) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16443547829)) (node (node (lf 5704687637) (lf 1144030866671910996) (lf 5704687637) (lf 5704687637)) (node (lf 105015777091751) (lf 123157382692916) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430134471) (lf 127552879132686) (lf 14430134471) (lf 14430134471)) (lf 3244301)) (node (node (lf 10551960982613777367054) (lf 6346391613663047041048) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1548469) (lf 698134917183275016) (lf 1548469) (lf 1548469)) (node (lf 8523604055) (lf 127554355527716) (lf 8523604055) (lf 8523604055)) (lf 3391821))) (node (node (node (lf 10134560903) (lf 878307490654584856) (lf 10134560903) (lf 10134560903)) (node (lf 130303739125925) (lf 7822239229252087496734) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027399367) (lf 1044936279022436408) (lf 14027399367) (lf 14027399367)) (node (lf 15906726091) (lf 828759097049808944) (lf 15906726091) (lf 15906726091))) (node (node (lf 96217938911371) (lf 954870335466537012) (lf 96217938911371) (lf 96217938911371)) (node (lf 105564995960976) (lf 7527091332868290822190) (lf 105564995960976) (lf 105564995960976)) (node (lf 5436448841) (lf 7674674271766769500168) (lf 5436448841) (lf 5436448841)) (lf 9372058511608756486326)) (node (node (lf 47832447049751) (lf 6715299469142098378768) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362543159) (lf 116560447045686) (lf 4362543159) (lf 4362543159)) (node (lf 1761481) (lf 107762072190996) (lf 1761481) (lf 1761481)) (lf 3522845)) (node (node (lf 88255274414894044026257412) (lf 6641611576436974796824) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114341567) (lf 10403020812) (lf 17114341567) (lf 17114341567)) (node (lf 1585337444088922192) (lf 114361021104176) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 3490135))) (node (node (node (lf 110510650499205) (lf 810734798842003486) (lf 110510650499205) (lf 110510650499205)) (node (lf 61026184060971) (lf 116558836432926) (lf 61026184060971) (lf 61026184060971)) (node (lf 8560226109437932765320) (lf 1071986464089030764) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 69826438291503) (lf 8560226100085774745656) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 44533509398537) (lf 12215148598) (lf 44533509398537) (lf 44533509398537)) (node (lf 64325255864357) (lf 116559910174766) (lf 64325255864357) (lf 64325255864357)) (node (lf 123159329702032) (lf 81373255860236) (lf 123159329702032) (lf 123159329702032)) (lf 15839494332)) (node (node (lf 7896026202252887867526) (lf 7822194185559232315408) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953526425) (lf 8265096213702441074752) (lf 12953526425) (lf 12953526425)) (node (lf 778315) (lf 9076680871163843870740) (lf 778315) (lf 778315)) (lf 3408175)) (node (node (lf 1035927981061849222) (lf 7527091320773662916632) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 869299194305118384) (lf 828747553117241358) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892515) (lf 127556503011396) (lf 1892515) (lf 1892515)) (lf 3309923)))) (node (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 7046832137) (lf 116558433779736) (lf 7046832137) (lf 7046832137)) (node (lf 125907840344261) (lf 16375832692) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443613413) (lf 130857722298476) (lf 16443613413) (lf 16443613413))) (node (node (lf 42334217707533) (lf 864785697394393132) (lf 42334217707533) (lf 42334217707533)) (node (lf 131404458746023) (lf 98967589650476) (lf 131404458746023) (lf 131404458746023)) (node (lf 112713566560397) (lf 101164197019656) (lf 112713566560397) (lf 112713566560397)) (lf 2007157)) (node (node (lf 12013707411) (lf 13691543628) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 109963242962996) (lf 1499191) (lf 1499191)) (node (lf 14295802005) (lf 828739305840508940) (lf 14295802005) (lf 14295802005)) (lf 3293443)) (node (node (lf 1269907) (lf 105562780467216) (lf 1269907) (lf 1269907)) (node (lf 855787295240175770) (lf 123158993305676) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 15101305045) (lf 7305793441184017317910) (lf 15101305045) (lf 15101305045)) (lf 3408193))) (node (node (node (lf 13221568645) (lf 9664225296) (lf 13221568645) (lf 13221568645)) (node (lf 26941055082509) (lf 7895990176750040891422) (lf 26941055082509) (lf 26941055082509)) (node (lf 40136939708425) (lf 1044926383417786406) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577847527) (lf 7231916401692590342182) (lf 16577847527) (lf 16577847527))) (node (node (lf 1171471) (lf 918829992434565166) (lf 1171471) (lf 1171471)) (node (lf 3288702993) (lf 112161729380396) (lf 3288702993) (lf 3288702993)) (node (lf 7449747527) (lf 7231871349203642138632) (lf 7449747527) (lf 7449747527)) (lf 69826975031351)) (node (node (lf 117110136316053) (lf 14362894422) (lf 117110136316053) (lf 117110136316053)) (node (lf 135801968418967) (lf 7822284278442500816950) (lf 135801968418967) (lf 135801968418967)) (node (lf 14430036119) (lf 8781388847497343172622) (lf 14430036119) (lf 14430036119)) (lf 3522833)) (node (node (lf 999903581552459918) (lf 7526983234382605828120) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362592303) (lf 747682759421771784) (lf 4362592303) (lf 4362592303)) (node (lf 8523603999) (lf 11006902308) (lf 8523603999) (lf 8523603999)) (lf 3408207))) (node (node (node (lf 11208351879) (lf 954852741401444376) (lf 11208351879) (lf 11208351879)) (node (lf 130304007577741) (lf 9371765731446508404766) (lf 130304007577741) (lf 130304007577741)) (node (lf 13490512009) (lf 936856485035114564) (lf 13490512009) (lf 13490512009)) (node (lf 1071986469458493610) (lf 882802292578353200) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 783705509597364358) (lf 1008913530995081268) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 92487031301390908245950482) (lf 9371765740242601426990) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5436416017) (lf 7674728314962298044424) (lf 5436416017) (lf 5436416017)) (lf 16577798329)) (node (node (lf 87421443301511) (lf 83572547584016) (lf 87421443301511) (lf 87421443301511)) (node (lf 35737953542169) (lf 9371909859828724056118) (lf 35737953542169) (lf 35737953542169)) (node (lf 1745097) (lf 130851816718356) (lf 1745097) (lf 1745097)) (lf 3473695)) (node (node (lf 810742502000967812) (lf 7822203197156533583896) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12819226783) (lf 828747552983023628) (lf 12819226783) (lf 12819226783)) (node (lf 123709958095056) (lf 135251742343216) (lf 123709958095056) (lf 123709958095056)) (lf 3440987))) (node (node (node (lf 900799099506311300) (lf 954852741804097566) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 61026049810471) (lf 9371909846634584522782) (lf 61026049810471) (lf 61026049810471)) (node (lf 13758980235) (lf 81372987424776) (lf 13758980235) (lf 13758980235)) (node (lf 139654017663206) (lf 891820486949388356) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 97316511015053) (lf 1144014369366499382) (lf 97316511015053) (lf 97316511015053)) (node (lf 93091568025198314593337364) (lf 139649654702126) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102158438002440724053245970) (lf 7305577262904345001996) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 70927023792223)) (node (node (lf 13745439023113) (lf 6715398548333900709904) (lf 13745439023113) (lf 13745439023113)) (node (lf 1007677) (lf 117660629778496) (lf 1007677) (lf 1007677)) (node (lf 1810643) (lf 8560226080294565445652) (lf 1810643) (lf 1810643)) (lf 3326257)) (node (node (lf 2617548809) (lf 100065759117336) (lf 2617548809) (lf 2617548809)) (node (lf 106115624272048) (lf 10403086356) (lf 106115624272048) (lf 106115624272048)) (node (lf 1990851) (lf 13154385988) (lf 1990851) (lf 1990851)) (lf 3178861))))) (node (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 3825524745) (lf 8265006119719660945432) (lf 3825524745) (lf 3825524745)) (node (lf 680003) (lf 11141341222) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 135253218738246) (lf 7047258181) (lf 7047258181))) (node (node (lf 5033271307) (lf 10940039198) (lf 5033271307) (lf 5033271307)) (node (lf 91277957943850287122169870) (lf 7084333445201925619756) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 42336231399437) (lf 7674512142180183867400) (lf 42336231399437) (lf 42336231399437)) (node (lf 1144045712696983726) (lf 9003083079038570184784) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 97316510998665) (lf 12885450816) (lf 97316510998665) (lf 97316510998665)) (node (lf 99517816152213) (lf 8264961099116549947444) (lf 99517816152213) (lf 99517816152213)) (node (lf 46734814781461) (lf 91268860657676) (lf 46734814781461) (lf 46734814781461)) (lf 140204243271902)) (node (node (lf 1261038683667218452) (lf 6715425569931664982032) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 11585104751533025017898) (lf 112163608428616) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1826971) (lf 101165136543766) (lf 1826971) (lf 1826971)) (lf 3522869))) (node (node (node (lf 2483101701) (lf 3539327) (lf 2483101701) (lf 2483101701)) (node (lf 3154485291) (lf 123155503644696) (lf 3154485291) (lf 3154485291)) (node (lf 8412670172895966150788) (lf 792723704772952100) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 16375611508) (lf 15369543845) (lf 15369543845))) (node (node (lf 112709673787531) (lf 954857689941966892) (lf 112709673787531) (lf 112709673787531)) (node (lf 8781505959783715651726) (lf 100067101294636) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306155323533) (lf 129751499767816) (lf 130306155323533) (lf 130306155323533)) (lf 2007283)) (node (node (lf 3556941843) (lf 963886881576763476) (lf 3556941843) (lf 3556941843)) (node (lf 65424633159703) (lf 7896161325630509187124) (lf 65424633159703) (lf 65424633159703)) (node (lf 47834326425623) (lf 90169483231246) (lf 47834326425623) (lf 47834326425623)) (lf 3482023)) (node (node (lf 156136825651212) (lf 112159850332176) (lf 156136825651212) (lf 156136825651212)) (node (lf 4094074925) (lf 9371954912317672259668) (lf 4094074925) (lf 4094074925)) (node (lf 1810637) (lf 1044917585512824854) (lf 1810637) (lf 1810637)) (lf 3547567))) (node (node (node (lf 13221666949) (lf 783715955561054232) (lf 13221666949) (lf 13221666949)) (node (lf 90673421238059478307651620) (lf 7527082316872943042590) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535120437257) (lf 936845489918836784) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 7674674288259443916838) (lf 15503777959) (lf 15503777959))) (node (node (lf 2080497675) (lf 1144009973803499566) (lf 2080497675) (lf 2080497675)) (node (lf 97318524526737) (lf 117659287601196) (lf 97318524526737) (lf 97318524526737)) (node (lf 7449665551) (lf 7231916385199915925512) (lf 7449665551) (lf 7449665551)) (lf 17114783975)) (node (node (lf 954862087049461892) (lf 17046986878) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076626847213796245654) (lf 7896107283534492270646) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101255893) (lf 6789077440436839301140) (lf 15101255893) (lf 15101255893)) (lf 3408153)) (node (node (lf 1351843) (lf 6641602569237720039448) (lf 1351843) (lf 1351843)) (node (lf 8523341879) (lf 936833943771676680) (lf 8523341879) (lf 8523341879)) (node (lf 17114587295) (lf 127554489745446) (lf 17114587295) (lf 17114587295)) (lf 3391829))) (node (node (node (lf 1122313) (lf 10201096216) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488486564) (lf 7527172388865490616350) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15638012101) (lf 1044943975603830854) (lf 15638012101) (lf 15638012101)) (node (lf 15906676941) (lf 7674728341350577111096) (lf 15906676941) (lf 15906676941))) (node (node (lf 9346855575561) (lf 878307492667850806) (lf 9346855575561) (lf 9346855575561)) (node (lf 16308953267) (lf 105564793733166) (lf 16308953267) (lf 16308953267)) (node (lf 53331750363153) (lf 8560181037701221892104) (lf 53331750363153) (lf 53331750363153)) (lf 1908921)) (node (node (lf 118208171532435) (lf 86871082516496) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416639157) (lf 109964048269376) (lf 12416639157) (lf 12416639157)) (node (lf 1646745) (lf 7231952420594004721684) (lf 1646745) (lf 1646745)) (lf 3326245)) (node (node (lf 1368103) (lf 7379508360984463310872) (lf 1368103) (lf 1368103)) (node (lf 11806208975238779568176) (lf 1062934733606715404) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925349) (lf 127555697705016) (lf 1925349) (lf 1925349)) (lf 3408225)))) (node (node (node (node (lf 1204359) (lf 3162487) (lf 1204359) (lf 1204359)) (node (lf 3288637449) (lf 7822320290746845429784) (lf 3288637449) (lf 3288637449)) (node (lf 1728707) (lf 13154607172) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 134154378182736) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624270987) (lf 1144021518340046878) (lf 13624270987) (lf 13624270987)) (node (lf 131403519221931) (lf 9371729710346070769708) (lf 131403519221931) (lf 131403519221931)) (node (lf 59928551661581) (lf 7231799291609604079624) (lf 59928551661581) (lf 59928551661581)) (lf 7986896947)) (node (node (lf 792713258540826760) (lf 954873083104755784) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 134702591025317) (lf 7527136372163099492404) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308438262509879316) (lf 114358605185036) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 1148553160883421374)) (node (node (lf 101715094462601) (lf 98965710602256) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548443) (lf 139651399532616) (lf 1548443) (lf 1548443)) (node (lf 1810525) (lf 127553416003606) (lf 1810525) (lf 1810525)) (lf 3359035))) (node (node (node (lf 4630618117) (lf 878307490117713936) (lf 4630618117) (lf 4630618117)) (node (lf 11745452171) (lf 7822194193255813709854) (lf 11745452171) (lf 11745452171)) (node (lf 963880284776317062) (lf 1044925283906158628) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047274567) (lf 6789194542823244169252) (lf 7047274567) (lf 7047274567))) (node (node (lf 112711552835717) (lf 11544059948) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719405) (lf 7896071249239915102252) (lf 3288719405) (lf 3288719405)) (node (lf 8117504253868195217548) (lf 9127854088) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2007253)) (node (node (lf 46732801155093) (lf 14228676692) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730988573316399126) (lf 8265105214304626065460) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12617996332616565440534) (lf 107761669537806) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3178761)) (node (node (lf 1288081172555022350) (lf 117657408552976) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 12953559213) (lf 139653010145376) (lf 12953559213) (lf 12953559213)) (node (lf 8523620447) (lf 107763145932836) (lf 8523620447) (lf 8523620447)) (lf 3293509))) (node (node (node (lf 1543577607) (lf 878300893584719896) (lf 1543577607) (lf 1543577607)) (node (lf 90673421238059478307602444) (lf 7084369466302363254814) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912455614661) (lf 882806692436803640) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108541542600) (lf 7231952435987167510576) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 96216999387275) (lf 900818886352986164) (lf 96216999387275) (lf 96216999387275)) (node (lf 105564995961004) (lf 7896017207143898185774) (lf 105564995961004) (lf 105564995961004)) (node (lf 12322920488879407054862) (lf 792708309798223880) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 16577781943)) (node (node (lf 47830836387863) (lf 6346364587667236257808) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737953558581) (lf 112162400469046) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101255881) (lf 91269397528596) (lf 15101255881) (lf 15101255881)) (lf 3440925)) (node (node (lf 1351717) (lf 7895981166252251250712) (lf 1351717) (lf 1351717)) (node (lf 12953575607) (lf 698136016963354636) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457348688) (lf 101166881374256) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3408215))) (node (node (node (lf 4899151881) (lf 774708756708950046) (lf 4899151881) (lf 4899151881)) (node (lf 8707709976289488437388) (lf 7896125284738862252062) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027399305) (lf 1071971068778758224) (lf 14027399305) (lf 14027399305)) (node (lf 1067481769849749676) (lf 7674737348549831868472) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 26939175837705) (lf 954870335600754742) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339638579221) (lf 112161863598126) (lf 31339638579221) (lf 31339638579221)) (node (lf 123159329734856) (lf 1044909888931430408) (lf 123159329734856) (lf 123159329734856)) (lf 16376496348)) (node (node (lf 6715326495144419672198) (lf 7084324422609508073488) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115288703129) (lf 112163071557696) (lf 106115288703129) (lf 106115288703129)) (node (lf 761931) (lf 7305793440084505690132) (lf 761931) (lf 761931)) (lf 3457325)) (node (node (lf 819750800901554310) (lf 9371756720948718764056) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 11806492703664571351088) (lf 738675560569667598) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1925351) (lf 12349079608) (lf 1925351) (lf 1925351)) (lf 3514795)))) (node (node (node (node (lf 1335435) (lf 3219847) (lf 1335435) (lf 1335435)) (node (lf 7046733833) (lf 7896125281440327368728) (lf 7046733833) (lf 7046733833)) (node (lf 97926681079912863791333380) (lf 15570526312) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 130857453863016) (lf 16443580645) (lf 16443580645))) (node (node (lf 5167489035) (lf 810742501865848876) (lf 5167489035) (lf 5167489035)) (node (lf 131403519221903) (lf 7527082324569524437036) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912724082885) (lf 90169080578056) (lf 114912724082885) (lf 114912724082885)) (lf 16577880275)) (node (node (lf 936845489248239752) (lf 13423370312) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 9002839869819446395028) (lf 105565196386356) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443416787) (lf 135249326424076) (lf 16443416787) (lf 16443416787)) (lf 3195139)) (node (node (lf 12416393353) (lf 9371765723749927010320) (lf 12416393353) (lf 12416393353)) (node (lf 1466539) (lf 9371900864724097204300) (lf 1466539) (lf 1466539)) (node (lf 6241820749) (lf 6789149499130388987926) (lf 6241820749) (lf 6241820749)) (lf 3522875))) (node (node (node (lf 9463472261) (lf 954870333050617872) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131685) (lf 6641611579735509680158) (lf 26941055131685) (lf 26941055131685)) (node (lf 1646665) (lf 792724804284579878) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 8781532974780047196196) (lf 16577798375) (lf 16577798375))) (node (node (lf 918828891648401546) (lf 810743601377476654) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3288719377) (lf 109962706092076) (lf 3288719377) (lf 3288719377)) (node (lf 8707854109071898083468) (lf 738665114269679624) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16443416757)) (node (node (lf 83418980840614172431630340) (lf 14362001443) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101717107859607) (lf 139650057355316) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134423) (lf 130851414065166) (lf 14430134423) (lf 14430134423)) (lf 3293453)) (node (node (lf 855771350710796430) (lf 6420178589958019465240) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1548461) (lf 698136016694919176) (lf 1548461) (lf 1548461)) (node (lf 6376054815) (lf 129753378816036) (lf 6376054815) (lf 6376054815)) (lf 3440973))) (node (node (node (lf 11208302727) (lf 900809545872900120) (lf 11208302727) (lf 11208302727)) (node (lf 103915728511141) (lf 7896026205547059920926) (lf 103915728511141) (lf 103915728511141)) (node (lf 128107132035271) (lf 1071957876786708536) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726059) (lf 7305793455477668479024) (lf 15906726059) (lf 15906726059))) (node (node (lf 96217938911367) (lf 963869282075697204) (lf 96217938911367) (lf 96217938911367)) (node (lf 105564995944592) (lf 7822239238048180518958) (lf 105564995944592) (lf 105564995944592)) (node (lf 6510223437) (lf 8560117987306438590472) (lf 6510223437) (lf 6510223437)) (lf 2023669)) (node (node (lf 84023517546404981246148614) (lf 7084234350616960499728) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35737953558553) (lf 9371900852629469298742) (lf 35737953558553) (lf 35737953558553)) (node (lf 1761433) (lf 108861583835156) (lf 1761433) (lf 1761433)) (lf 3359007)) (node (node (lf 99517413499013) (lf 6715398552731947221016) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819292335) (lf 738675560435449868) (lf 12819292335) (lf 12819292335)) (node (lf 1585337444088905808) (lf 127555160834096) (lf 1585337444088905808) (lf 1585337444088905808)) (lf 3539287))) (node (node (node (lf 110511187435657) (lf 819741998096760862) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941189316623) (lf 9371900839435329765406) (lf 26941189316623) (lf 26941189316623)) (node (lf 1663051) (lf 76974940848136) (lf 1663051) (lf 1663051)) (node (lf 8523735087) (lf 1044936277210497080) (lf 8523735087) (lf 8523735087))) (node (node (lf 10035389090457605750796) (lf 12214362166) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 64325255864341) (lf 9371900848231422787630) (lf 64325255864341) (lf 64325255864341)) (node (lf 1008921229187940496) (lf 6051198665889813790732) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 134156258083004)) (node (node (lf 7896026205551489900678) (lf 94567664025616) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 864792845495992472) (lf 116561118134336) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 680011) (lf 882786899415564308) (lf 680011) (lf 680011)) (lf 3440943)) (node (node (lf 8486322024707295297670) (lf 7822239225953552613400) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 869299194305118384) (lf 882790748645785614) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990891) (lf 129755526299716) (lf 1990891) (lf 1990891)) (lf 3178857)))) (node (node (node (node (lf 7158066364012550996100) (lf 3408255) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046897673) (lf 9371900836136794882072) (lf 7046897673) (lf 7046897673)) (node (lf 8412670172896167502018) (lf 16510050422) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676933) (lf 135255768875116) (lf 15906676933) (lf 15906676933))) (node (node (lf 5167489029) (lf 918828887084204067) (lf 5167489029) (lf 5167489029)) (node (lf 131403384938639) (lf 9371756731943835041836) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886871693) (lf 107761266884616) (lf 130305886871693) (lf 130305886871693)) (lf 1675403390463148084)) (node (node (lf 14161191059) (lf 13690830915) (lf 14161191059) (lf 14161191059)) (node (lf 31339772796951) (lf 9371846808334429126708) (lf 31339772796951) (lf 31339772796951)) (node (lf 16443416725) (lf 8707800028486463782924) (lf 16443416725) (lf 16443416725)) (lf 3318163)) (node (node (lf 1269899) (lf 9371810759746200797200) (lf 1269899) (lf 1269899)) (node (lf 1548349) (lf 139651667968076) (lf 1548349) (lf 1548349)) (node (lf 15101305037) (lf 7674728322658879438870) (lf 15101305037) (lf 15101305037)) (lf 3440961))) (node (node (node (lf 10000375941) (lf 13087408144) (lf 10000375941) (lf 10000375941)) (node (lf 59926672416805) (lf 8264925058224903012382) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729796874311) (lf 1062940781927301158) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911047) (lf 7674638259462424887334) (lf 16040911047) (lf 16040911047))) (node (node (lf 25840603766799) (lf 954858789453594670) (lf 25840603766799) (lf 25840603766799)) (node (lf 35737416605713) (lf 9371864818334892130348) (lf 35737416605713) (lf 35737416605713)) (node (lf 5436399631) (lf 7674593206973476683784) (lf 5436399631) (lf 5436399631)) (lf 13798732086116386390070)) (node (node (lf 810731505810817156) (lf 1144031966183538774) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015642742935) (lf 7896071254737473241142) (lf 105015642742935) (lf 105015642742935)) (node (lf 16577650839) (lf 7674737325460087685134) (lf 16577650839) (lf 16577650839)) (lf 3227925)) (node (node (lf 8191210140077751713934) (lf 7822131139562495524888) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592287) (lf 792718755695558664) (lf 4362592287) (lf 4362592287)) (node (lf 17114603743) (lf 96768163708966) (lf 17114603743) (lf 17114603743)) (lf 3457359))) (node (node (node (lf 13355835527) (lf 954870333587488792) (lf 13355835527) (lf 13355835527)) (node (lf 103915460010125) (lf 7896071241543333707806) (lf 103915460010125) (lf 103915460010125)) (node (lf 128106595147913) (lf 1044942876092203076) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941613) (lf 7674737344151785357360) (lf 1941613) (lf 1941613))) (node (node (lf 783713206245908618) (lf 12080930868) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12282405043) (lf 7527136368864564609070) (lf 12282405043) (lf 12282405043)) (node (lf 6510223377) (lf 8560172030501967134728) (lf 6510223377) (lf 6510223377)) (lf 2023609)) (node (node (lf 100615985504407) (lf 9371630615761105649680) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825639449) (lf 123157516910646) (lf 3825639449) (lf 3825639449)) (node (lf 14295834777) (lf 135249863294996) (lf 14295834777) (lf 14295834777)) (lf 3490079)) (node (node (lf 1026919682631049378) (lf 95667712540696) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 17114325167) (lf 882790748511567884) (lf 17114325167) (lf 17114325167)) (node (lf 942181) (lf 11812208688) (lf 942181) (lf 942181)) (lf 3490139))) (node (node (node (lf 900803497552822404) (lf 954870333990141982) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 61026049810447) (lf 123155906297886) (lf 61026049810447) (lf 61026049810447)) (node (lf 1053954476615417994) (lf 6051198663690790535176) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1144045712696983726) (lf 8560226106682844512324) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 114908697059469) (lf 900827140743299136) (lf 114908697059469) (lf 114908697059469)) (node (lf 93091568007182266614972436) (lf 7084369478396991160372) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16309215443) (lf 7674512144379207122956) (lf 16309215443) (lf 16309215443)) (lf 115457138711704186634747998)) (node (node (lf 31337759301653) (lf 7084333429808762830864) (lf 31337759301653) (lf 31337759301653)) (node (lf 516147) (lf 9371909865326282195008) (lf 516147) (lf 516147)) (node (lf 1810635) (lf 1044916486001197076) (lf 1810635) (lf 1810635)) (lf 3277107)) (node (node (lf 7046750245) (lf 9371765728147973521432) (lf 7046750245) (lf 7046750245)) (node (lf 106115490054320) (lf 747682760227078164) (lf 106115490054320) (lf 106115490054320)) (node (lf 1990819) (lf 114362497499206) (lf 1990819) (lf 1990819)) (lf 3244397))))))
set_option maxRecDepth 524288 in
private def p29336 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x66c0df41b7833606da211c4090845107e204841e9eb301847ac428d83960a327b5c05d1ed51b4e1ed86d29ddf10247774ebd8b4e3af27cfc4a508453e761cb839306853e6e0ac801e9f33040403e426f820e01e2134c269071a09ba7cbc64708ba3b7a7cac10100f13ca60808f549d5701643a9c63f1dbd12ae30f84aa853b0f5c75542998ea60e1c3f7879483eb015c0e48f290c820a6414e81f49f271f9c2e74f9180ae0ce27c7c47d096507d60fa833186620e723fdc03d08d20d223d7c7fb0f5d3e360ba801501b93bee2e18efa9f1718f432986029dff16bc77f4f89839207d40f9833105150ce60e483388a77190c29d47c790321f1a7c3ceb707cd3e1678e858d0246140276bc0651dad10662008418851b195c14643398c8a0ce27c1c6190c9d3e0631a864e9eff00f430c8f250ac201fa350c60f0a121a827bec2410c16123c7b64f7b832a3de601c807e9eaf18647ab4f778b7e17727abc51d1ead1e3e40e878f070d3dd630a8f5e9ee717dc3404f71832a00e403d4431881618e422f8430901f07244074425881210927b7c5e70d0112ae204804309553db632886609ed70a4c7794f698be617d400f4f6786660e727b2c015000e02c2255c4ab084512a6254849d0b190a361468253011a08ca7b1c6c10c05114e229864e9ec307240fa471f8e3e1eba7afc6530cdd0ce619c81f49ebb194c3404f5788123d5a7adc74d0eb13d5e0238f569eb318ec77b4f5788ce10927aac19701013d4e1f085c703753d4600180130c46146c2124f4f8a3a05023fdc7fb0c953d362c284ac8ff71f8c3fd4edb80ca3b6a7a5c6230a363c92341c4090d050d260c8805500fd0d1e1a3839106913d26003800302dd3d1e0018170885b102c2164743900e1d0a76ac47301010c6e02f8430862f0c6c1c58316901f019476a453b8a7610b23fbc57b02ef0f6c385417382ee003c0b946bf8d963bd2316c62d0d7e36d41098de68d7f085c10f8dac8c5b329464e8215192d181631686050d16192c3fb8815101e1afa655cc7d19560be464b4f45838e01040ee4f43877e16c47884f4186be0d441ad89f09e7f0e24386476f90121dba79ec227050d079631381e4837b0e3c1c485c103793cee1eb83409e7313645ce4eb383363acc2c64827904e1e5e1c387a70f2d3cde19688210f17204c3c54f35811202ca799c1cb0456007a798c3d107e91d8e14a86808d4718440ea86a30ec6202e403880a9e5f0b7c1ce4f2d808e0502795c1c90c82180a29bc1230a6e1402794c64100ae07ca793c01501b51f2640987c89e4b1024234803d08493b460e08ed103a93c8e3f385d0882f100420b4f219e423c8c6e381f91b693c8e10882051b513c866d58dd703fe36fa78fc4010c0e111420b4f1d8d26163278dc6b70de5046e08d81408177171c1f0870c816f02dc00280ba8d0b0f643424f119e221742369c5c30da61c2a78cc3c5029a06c278bc3c9019606ca78ac3d50d821c2a789c5d31e230fac787c7ed0fde1e8a0ddc19b03753c362df8f069e1716442e64f098b4a1abc37b4f0787aa1c32782c5311e071c943ad46918b4e1bd21ffc6f30dea1a440a4c61d0c05050e0a1800702910ff60e3803b0c4a0c3c0f1408387fe0e241fe40818106000c0404719808e108238bc0010e321c5a21ac06308693c06360870b0b061a6a77fc5d30e063bf640d87e49d8b0b1476247498fd2150e4098748886b102c2a1864308693bee1ef870e9df3186420f4ef783920cdc0fa4ef587b61c22779c1c90c7607ca778c2e7073910be205842e901b10240e38049003d1c7e38f880c97f72fec2c64eef8c4e01242114eed8fc61eba217c53d08aa10ba3b3c11d07391c8e39187668123067c048428b85220a2c1ce4eeb881610ba76fc40b08613b6e2058ede8e571d842e9872b0fe11d5e76d87569dd319c41534ee789963b96393875c9dc71f942e94ea58c4219ba3dfcea50f7d3b86329867c83ef07dc32086450e1d3b7e32384309dbb07240fb4edb903a1f9276cc40b08693b5e20586470869205e32f824690231eac39ac8110e691eee1d883fa8f5b20743dd4741826e1eb440387408fff20443ff47878e561e1a3d4c8170f513b5632381f49da71f943e6c81d0f991f563a687e68e4f1c9c3df476d90321db23e8c7ef0fa91c9639287d08f1b1f543f7878c9da31ebc3f187649d9f169c25a4ecd8f0a204c3a74ecb84520a8a764c5f10bee19f2763c5e50bce19f2762c3af07e93b0e1b78e969d83072c0e6839c9d7f08a41354ab793460afc55b4ebd876e19b437b4ebb83fe36ea3f9c3bb0fe53ae6393873b01ed3ade3ce874d90321d3275ac0d703793ace09181ba8f0720643c14eb1881a103c2c64eaf89f6143a756c4fb0a613aae16f8ea984520ecc1ce472d8e5a1f342984ea7850e0e1419647f385b60cb2342c19b02be06ea341c6230849038634185ef0d09037e06f800d01c11e9639587a48e2b1c543f985e29d4b20244114ea3850e208c3bcc8090ef11dce40e87729d43046c00f4e9f833606f274ec79b1d3720743ab4e99904a1d7e3f7875e9037207440d4e97875a0fd274ac3eb1d27206c40e879a8e531ca43a94e918132069c39cc0f70e9a206439c43ef8b5a174a1f6c3ef06f20fb2747c595074a0692746c5b1077e06c22ebc47b095917562eb856b0ba93a2e32e839b0b19) (ReplayFast.packedGroup 6 0xf3c1b583f88f6f0ec4817464387ba4072289c64308590bfe27584ed09a6401481b83af0596410c2d082ff16922d3c5b184790dea1bac2dc859b205e40fc1fd865f15b6296c1dc80cb0cee133c3de87c10e4e1ed43c88761104612440da8705082614a45aa854716b50bfe2759037075e168417f90330b3616645ca42ffa06e0ebc16584eb09da134c17f902f207e0fec1dc8513172a2e2457a8a7508f2032c77385511741144e81b83af20690bfe81b83af05960fec28185a1206e0ebc165904309d613b426983b907a20f4c17f8b9f171e2a0c57e84790de61bd4065869d0cbe3b9c5d6855320710ff62dc84790f7d0bfe1e983d1206e0ebc2d084eb09da134c1fe82ff14e229ac37a84790826197c24887b30f9a40a42a88a7a87fb0ebc81886f30dea1a7432f867715de11e420984910f661edc3e687c920522be42a98513025a277a17fc5bd206e0b2c04183af20860f4407083d30726140c2d0900509d613b426982ff0126042407f80a908420ff482080cb0dea2bac13184131c6e396c1078ce0a08311e426787bd0f6a1bd432f849487fb038457780cb1a6d0bfe2de826504d6197c1fe82ff08f2410217fc6eb099e1ef417f90418aa241021fec0bd021e0ff437942ff839e0d343c187b50f22124420985070a0a1bcc1878b1d05b60bfa823c6770e053b9e2dd815508563b9c0da5045825606923dfc7030f7e133a821c3d507f541065cf8b4f170e2bbc5cc8a71078a16e433b842b0d7a032c38287bf09a140fe1e983fb020a205281bc5db206d40f61b88082a06f40dc1d6903b8d621bca81ccb8f173e2ea451484790b2e104c24887b70f9204b428947938f26209281bc3b10b421bcc37a861d0dca1b84041810d03be18b281ac5a120671abc3794827904e1c12818c67715d540be164902d87a20fea28bc5170b1940ae2a88b98a05316e421586bd09f614b2813c5591729409635e8700a0471564595502185e21e3a80fc3a70b2e028409a81a8a03b034c40a501b81a60a9a80cc7b90ea1405e01d807ea02b1f4441250138c4a077a808c47f0b19403e3a687469d2f0f3c1b18e96a01b052c805c6b90689402630d81dea00f0ec44a85005879e0dac1d883f8a007018c7754951879e0da41fc494d92a2032c4a650018c3600ec0f04fa388be3e8a229c61908a53a8602d8ea09fff0474174477f850e1de43bf4ffd8b7e1c2a20cc50908311fd602e87f49ee717c47b945398c4e14e2186c04506193fee2e28e9e9ff31a541744ff7807e051a7fac62700923f1277bc0611ded3fce26b8a269fe31f3c2964fef808610827f6c65b04653fae2c68fe9823e14027f3c30f03c514e602484248a6b14e429a858c9fcb147438c4fc780923f1a290c0470a411f7e02187de861b186c18681e2863718e418d4f858c263e12231c4630c9d197623d865c9fc70b7c1a2445780ca3e2218dc45706353f867ef8f890bca078c0f0830504a20a2c1ce833503dd3f7e12b830b03b93f7632381f29fb709441ce425f8616097a7ecc05700fd3f5e239803b06913f563e487c29fa700ec7e8c62503c53f3e16f83d706893f3605684b09f9700ec02b8fc69f93186c0f0425f84be07727e3c63b0c363f167b081f303c60a740f04fc3807607727e0c059086111ae01e846b00f912de14b80dc896312c42bf84b68feb0a7c3fa4fbf87b20d127dec6a70c053eee1b483f49f731dbc3bf4fb78ba21e443f34fb587a60fea7d9c6351eb920463058085005e09040518811082d3c7e2448f1e9f6316843774e918e9a3a3a199c33302e92d1e1f08a698b8e3a7a256c59f0959183e0178e908833183c20c4a5194a229a40a68b4694a305440a78a509f5f0e241a54fad8b0a17727d5c05700f93ea602b88069f4f17040dc45218a421a0a7d2c0591dd53e8e02c87ee9f3f18ec3274f998b8e06fa7cacc2d0b193e1624584169eff18543274eb584720bbc38d4e9189163c7a69ec61f084520761eb834290330f6440ac5c11d3d204e02a819100f5202625f84bd1a79201e14a87f58c8207ca3f9c64708651fbe31c84328fdb16542e846a39d623e120e0c1c10d451f8e1d58e908fc3119c7bf41f7839207da3efc4091f3d1f7602e8f9884df00dc13747db80a63e520eac1c103a9105620084148837100420d47d9869e1fca3d3c3dd1d691c1637587048e031bac38046ff8dd61bfa381c6eb0e051d863d387608eab1e9c3aa473d8f4e1cf23c9c7ef0f251e663f787ec8e431e64390477d8f321df238ec7e30e391cde3f187368f7320243dc476990121da239dc8090e751e1640987848f2320643c8471b90321c6a3dac8190f691e5640e87948f1320743c442dd900e0b72389c8150e25178e3fa85e28af31f842bc47c38fba15e23cac7d90af11e4e3ef85788f231f6c2bc44fd8f8613f21c3c795070d1dfe3c983868e371e441c342dd8efe0b72000c71b00011c4e38980008e3b1c7400047218e4200027d0c63f08593b560cb8ed48637102c18d41e5838e079229bc40f0a6d3cfe2df8f3e9e2f16ec78b471988121c62762c3d11d8910be031842e9df3102477c4233839608ca0f9c1c903e507c60e481f088ff103423f41e3838e078a0efc1c703bd07860e381e083df07240f7442188121082213c409084d10ce205843285d307341744501881e14020eec1c703b906e60cd81b8837f)) (q (ReplayFast.packedGroup 6 0x9040cd8a2d0c163df440188050e6e3bb43be841b082e021c21b8edf176518ce3198c5f0c163df4247843d0d13200c77684168c6718cc20182410ca218ec4388c29189e186c3058f7d091e180c3fe889f0d121c52438c63b073216247ac833910e2186c544c603218e1a6a438c587085216242a28c2b180630d4247852b1571141e004800b073216240248c2f0a0e30a2161c39b072a183415185810b0e162c2c48e8b08c60024005839915120b0c2088871042208345e48bc10a0f18ec30c83390c061b8c34d42c395122ed41208bb1071e0e6c1358463072a18341538c1b0042162c2c0819f033612d45e1860b1efa123c4018805145a1cdc776877d0836036c043c599017a09c407280a30586021c1df83a50b7606cc3ac874d0f22141c0d24a89871e0e6c1358463072a1834153858b0b0200f401d84b517b62a240818bf715792a260cf819b07360e5430680db054d224e28482f9153121c64388049007a2eea438cbc3007630aa306c8710c1a3012391c5b121391836306887118e2083c10881f30c762f22306c60d17a91c3e0cf819b18c118362c0858b08c600f425a838f073609ac4388c1b17b600f43068c2b091e2a2413c870f1849183601e821103f218342478c5f1de630ea306c1f90c1a00e432880211512198415b880512e61c8c039870f03aa272c0958bfe90e3306c2c0858b033e067440684b508c600ec1c7839b04d621c45da820317b207cc31d821d17c921c60cf819b048221c42478a890e1e038c5e5470f9512161c1ca81f30c8a1c3c33b8abe90e32f0c1018c3b03e618ec232c21d18bd118e1c7839b04d6433c231838f073609ac0ce8395033e11945e78bdb10e20a8c0e490cc90e32f6c0ce819f112621c463a8279187e072400f85f303e521c6449819f0336038c0ce819f1796072400f840910e12f6e5ed90cb17cd2f3e2328463071e0e6c135858b033a0e542c0819f096a102400f81c90546228c5e5889317b62f3c5f34bdb847a09046184bcb979609ec13b8c409797162c2c385810b122fc413c8bfa9147067c0cd80e288cb118c1c7839b04d6162c0ce83950b02067c0cd8c4b17b631346138465048612d4204801f03920a8c61b88930502038c5f94463871e0e6c135858b033a16040cf8bcb18962f6c8688c2708ca12cc25a8409003e072461b85f50bda07fc2318c4888cb309c121819d033e228c246848f188e3114204801f039217b461b842308ca07f45df50d1871e0e6c13590ce979f2f645e78bd704ee08fc44950cf833a067c8684bcb97960e3c1cd826b033a067c867823f04822f5c868c1e1038e17ac00f50cf871e0e6c135819d033e22bc866c8b3003d31761df83e8914706740cf88a11146007a5fbcbf7091a12245ef4bf797c6123c62e48718336228c43880cb17ee123c5e74c7198e207e41078bbc98e330941018bba98db31b41088205184931b661781f918792f2e0ce819f17ce2f2c00f81c7186208f41c7839b04d622ba5e5c38f073609ac5e58c3f18da07e46184c6d8bd60782630c10301b12f2e2c5819d0b02067c0e4801f081217ac25a90cd17ce2f2c0f08c309797102463085eb0c8208f4451848b18da0844638820f0c9e11c45e550cda19a08fc45950cd8bd6433412088b2a19b07845eb4893833a067c4498891003d432e11f8bd6a193053c0d74f1b8b4a0ed478d4ff58c8e01947fa50c7861e077a862c0a1034d406626b85930142069c80c90b88f3f1e2c3cf50c38cb21632860c1cb03920a8285fc595208942f60b3816b003d42ee2d786eb0b2a1e4285cc59320bd1aae35586b50c0542de1ec85c502da06ea85ac5ab0b5e2dfa859c595213542c61ec815f036d05862e28161037142be26590ad8e4e1f4a855c5c502c206ea854c5952136429e3ea85d0a14b137c2d690a38b2a426c850c7d50ba5427e06084df03661d5c2ea473d8e7a1fc284ec1b3049f1d5c2e84249849e0dec124509b875602640d34a658b5e16c45324e7f9cfe33ac21e8e82a13310e42238cd2a1270e8c1589092a12f15dc241850ca12b0f7c154c6c90b861c2a152c2a907260a92849c2270495424627d8794a11f15445c5508d87be1c32845c5a11eed42260658677050d421e2d086f49d4719dc7518704a10b19140f8508387a20b42840c37507f140c61d885a120621bca83fc3b10de941be2de83cd0d7a41ba83ec3cd0b7a1c0a83dc3d507f141e61e882c907e941de31081e09d870f4476150758d2e1402839c23705f53ffe34c8ffea0e30eb41fc506f82aa1c1474c81b4849b024c1264ee9817a3ba2836c75f050d41ae1b883f8a0d301840f750678c42077a832c6cb0e151d7e3af877aa0c70eb44a8506183be189431086f69d870b24761505f88f2125279dc1eb1e7541761e087009f770f3c7dd505b89d6404282cc4d70b99415e80a8530a06f16841db85bf07b61bd4385870d0cca40da82ac4790f29029605480a5003d414e2c284b2a0a312bc827c61f084941361db904b8b421bca824c47909214106196903f8f161d6a81cc64103e140de31e83fea06b206c38147cb8eaa1f2a72dc5bb1cb540c61ea85bf07f21b64385502d875e0b14816502f88f2133a09ec13d062940a602e801ea03b0dd40414ee78f321732772c0ad04d5396e06581b49c6f3b942674ce1879e0dac1fa48278dd61af416d88268f83) (ReplayFast.packedGroup 6 0x162c3108bdb04b601140ef83150dc21154149802288ab2fec5e48bbd04122f02011c0230b162f6c001833917ce201c350845510121c3c629821f18d5202662b821f18e51c3e2608bf9043e2fd2350c25b1145162e19c802317ce1a84149858b178e2edc5e08bf717922f7422d84bf1789162e0118be706721a84149858b18562fd46298bdd08b612fc628458b80462f9c19c86a10526162c2c385810b12084c5f98db317ba116c7ca8c3310111a866128bbb177a07ec5e0433980462f9c35086e706711a861c785810c421a8219cc339052625cc40384550e1e2fbc260880c92e70ce40328973178e2f1425f8bb692e72fbc61684bf101b36cc10b8c6a8d43096c350471f81c60442246c047091911565e38bb709822f3219ccc1317fe2f22011c02308da30c419c8be717e62f8c61543399806008c274845508da30c4082838f0b02188412d8f5f06721a8686386f286732fac10f8bf0804730bc6188c03021630a43108bdb04b6011401186e70dc225ca011c1df05d6067c0ce880d0046303c60b8bfd0416087c2248c07181a0ce48638c1f183a1a2c20c871f0d4130a66148c30985f30c40018bdb186a30a661786e7185130d66188c0300062f6c082846d08aa304c6168c330e1e131c5f7cbf9042e2fba619c641052a3d72616cc67042e30b2618cbe71771300e5f38bb9186218845ed825b008a077c16b8371071e0e6418a86e1181a087c60b4bfb97f6300a618cc2f0dce11b4614cbdd184b30a41098207184930a661c81fd185130be6028217182d30ae62a821718512fce10f8bf29827304c61e81fd185d304e10582171849300e62a820b18712ffe5de81ff17752fee10f820718792fde10a821f17752fce5e48213185d2fc65fc8c67098e31ca5f5cbf518a2131c62b4be98c42098c0f04be797d22f9c31d84731efd2f9e6038be3181a08040fd8be697d32f8c6068c17042a086c5f3cc0518122f9601d8bda97c71b945f0c38f0b021bca013c19d033e009a5efc63d0d012f6e12d907697b318947f344538c72114a5ebc61b0c9d2f2e04c88909023188c408490d833a067c0e48065003d0a4e149890c956b16f40d949a18006038a486c19f03360174071489f80ca3f72438c79d07cd1c5e3b787a08e1f30cc10b8c72891b06747a744658dca1bca18dc219187101d62438794804f17ac2f6801e804300846048027038e0724636402790e2009c01d807518120844602402780ea30240cf819d003e17ac013887108de0814108821b00fe12346028c07181a078c1b28f6080eb305c010c02710e23024010839b071e0e5430a84710c9e18d431d848d054600ec387826517960e6c1ca82a3151a0e3c1ca82bb07f62b9a013c02108ca009c3208f610c82194c2c38395113d009e609887108ca07240ce819f004e00ec00f840b17b5009e604887108ca2f644d0858b0b02072448684af00420e6c1c7826517be009c3238bd70e2e0c6c03a8ede804f162c2c084af004d1c5e62f82111855009e013871709160c6c03a8ab50872111463347178e2e31625efc19d033e007c2f585f90cdd268611a8be113422f7a5f0c03b219d26865f08f9713412f5e5eb821117c92f862148027047a12f46194bdf97c608f46d94bdd8c763dfa5ecc87108e62f625edcc13182212f460d4bd988ca18ec7bf80209343162c2c385810b122f8411e8f94921b06740cf8409007a007a232c90d181211946364971934202844b8490d9826067c0ce880d0b16160425781c710e200ec00f8bd918122f540cf819d038e00ec00f880d181e122c21c890d180e08142398c1697b3102c608402797b22f82011c19d033e009c406802297b312f45f44717897a318a20ac7a90e2e04a420a4bd18d4e1bca5e7c6a70d352f0e3738bc090e321c42328c16976b086462a481188c22042011c02300522f7a5d9cc0f087a30425d8c2b112ed2a261078219185125ce1c783992012433c022831491470e3c1cc863b2012433c7b086b1008a0d9c18a4027804e008c5eb489fa0ca19f2449c00b0c0521c6604821d1771201630f88049023146c20f480589463d7a3fec19d008a05023bec6531e551c562f7866e8c6706740cd853d02e118360eb8264891b06740cf8f6888cb0e3c2c086e10de5118e3738c42889f1b8418a40218042302218dc0f3091625ca161c97101362ad2010c02118310a7e04280e9014500861c7839b04d6118c0108bb9053e00f460785810b1600f425a824109190a7e5da803d007600e45ed8bd704222f943708bd117ae2f7c1c78581073216245f583190a46224a010cbd50042118c1c7839b04d60b0c18d844f08ca08745fc88a3053e080c61e4465843a119462f80490a0f083c617446581de10f4043444f889e0874633444f8482162c2c0863f1dbe113c25a8465091b123c55e431b85860c6c246821d18d50c6e2c58581096603bc1208067071e0e6c135811712e50b0e3708581071e1bda043c48f10210086231800900160e3c1cd826b0b16161c1ca858107321624745860d05460b0c107821d04320c6c0108c3318e6021c62b431b873216245eb8be517ba021e30d863b06722a22010c5810b16118c2c385891d160e6c1ca860d05460b0c107821d0432141c25a82a700420024005838f04d603bc3198c17010e123c5fb831b18b1021e31d824112e6021c3738c4e810f))) (q (q (ReplayFast.packedGroup 6 0x31460728c50a0cb0f6c832510f8622189418a4c2f85be30ba0e7c313073a073c11282469f170c4c3108efe9d4716e4751424b9f16092a2bbc5c5037d14c62d987ad0f9a133c2bb853099ff026c67f510d8b8a05b40df46458c8a0d12658ccbb19620854660510ba1c632746e0820b1bcd44260cc855702f1441e2e38eb0a1ff136487f51059d6e0fa2881c4f71c25440627d8bc18b6e2f0287fc0c301ed403e807818aa1f3166487c50fd85822e023dfc5b90f7d43ee2cc83a521f304b40d250ed83fe3702865d0ed21962e0279dc1631e750c261cb830904cd424e5da80bb0b8e18f484950ed86e243b287bc12d1d5d43d62f985f90cf943ce1e983f8a1e304b45d250ef81ce342a35ac3b30d6a19a437850ed81060ecc1fc839107661ac4319825b062543ae04d81a2a1d3086410e82031c9132f61008cbc9e0b43a43ad44ff89fe1b0c3548f04a08b0f342de904520f9339621d8ce486830b7c1a050e98a8606226edc1bb00b63a7a661cdbf1a560a046ed4cb7996e330a322c64500ba07ca6cbc1511b2d439e2db83cd12a6055482250e5a1ca084c1038da8a1cb32640fd8c96a1c7438c10482071949438e6e3821f193143863c4874aa1bf08546d450dd8a02430a86dc05502e9421681c90850e11436602b8f6098e70f7c63950d78d962ed286ac6d102da0d12869c14d065933be2de8f18996f32dc0ff8ceea1a30eec1ab83e893f70d841aa89fa942301a40368a1083ef171c1f081f685c30b841894ea78b8e02ec5da81bb1d3e19c435c814b017a3a9a865d0cb219e31b68668f1b0c662b2c5ce858f0cbe02646368b92a19f169c866c3b52075432e1da86b11d7a18cc3798b9d0cbe163c864c3a5218f026c63687fca18b3e1c0d0437b86f60f9a636cc6d0ea131ce33d867918e542e636587f70de542be0608eb8a13f3da43fe50979eb61ff2849ceb107fd421e7ad8c3c97272b2c5e68ba48727169c2d28b9284db0e4c1364b93874a2e4c3fe8bcd157542061d287fca08f16e4823506d832606ea82fc79b1d3630f2829c3bf1879411674c81b0a01b1c0480681b0a0531d3415f9018a04b073c18b50198f3a0faa774d07d1dd22ad27f3c57b20a53f76116839c9fb70ecc0ec86b30625314e2de8c529f3705747cd4fbf80a601f25c6c4dd17193e662158dfe9d733ae43ae4f97879206ca5f6c0c117d90cbe0ce82e11d510a0e1418385065d3cae06b8f2a9f2b075c09d83169f1b424c7c5c76f0ea13e1605e858a9edf171c3424f699d6e0faa534c175037507de0fb805d14d13d8e74d8f16944317947b7441d8cd610724e0ca2102aa27027a7c397071a0c4a795c0d5003d2d660dd8eb302e929664fd8b59029e2962782c2e30d353bfe1898315008a0782456c8ab115a180a4a0c9451282180a77ec2e30d523c0277dc4b508c212ca745c6c91df531d6170801e98e70ecc7548ec105c6180a638cf17079241b2636c7b91861317e1518c5f054d31ae7058db303fe3712633cd291a4e07fc69a4c63877e0eec52c4c6180823f2262fc05d1ec1316675b83ec98af03c46844c5585c60e72629c0bf036506b60aa81ac97271ff45c94c5181be34ac627c0c3018228fa626c1bb1d3e016c06e4c4b9d3a0f9a624c3b3060a3f6a623c5c707c22ed40dd8e9f0d92016c7c64c45802a05d2621c6970c0531062798e12987f015c0f74c3d818216ec0d94c3b857e2b2a61ccbb517be02ea61bc305073930d633d86029863136482f4c2f87b20e72616c761151118a60aa85b70361107620e862898570d841f64c298c061b3c0f683428d9f1b143678602984f0b6418a4c2585be3efa60ec6eb1dfd30662b79096982716b484f46478756406222bc64708ad301e1e98bbc980716ac7564bb185722ec25ffc3b121012fee26b90b881d316dc864408781d2021a5fcc3a9208900b60168f848667048419944fd880e13f216ec1c505b92f8e1d58bea8e0316f43804953878e2f8a319c3b512a5018e031863297ef0ec483d44198066106212fc04104bd14ee205853a97eb0f4c40a47a783361e9a486c40b12192fce1d890868fe701943f941e5809207925f8c3d51e0e3e2c3854bef87a642aa5f5c59b21892fa62cd8f8721892f9e2cd83e91d6e4312380c3cd0e012f8e2da902482ef16fc0bb4be187460afc1f34bcd8b32426a5e4c5bd1d36206c0d883230e011ff62cd87fc978f1c442d785d0978b05347464bc38d960d123f6c5ab0fd92f0678281b0977f16dc0a781b0977b0b2c1fd4bbb8ba22ede77e8700976b171c1f0870a951311e42cb857892e7057c1ec834092a71ac437848a387620f4c840480d85460a9c0449028901319b434847fd8136069a3f0c5bb0e161c1c1dc86711c6e06ca387c6c71ec51a865758b670572268a2c5c3e11f31141e2d984fb215e14ba231c62104c2078222ac0570fc10c3e09a812d12a50a4e30384168047306401182931862118c19c80210c42000c22a81e3061e2f82231c4631892085c6134463843a141a22ac455043e08746214455976a312218dc36706e605ca149c29317ce2ee431d86e708aa0c6c61b44558406081c621429385260ce401080030c2a078c373838f07321b8418a8f7f0aba159c3fe433980822fa2149cbe705262efc5dd8be7041a2f0a149c293184e1b9c54442938426083c231402398322f9c1c783990672) (ReplayFast.packedGroup 6 0x5c41a5441d9422052420e864d12812aee37288dc942303940408a1109ea2e34651441d957630ec633841d226a180a631d167074a318c88983e69877039427a8b8d18d52aee07284f31e7231aa46ec39301ca1a6416a83df18da05244568bb50e120a5414b86790cf623745838d2d018229fa46ec393176a0aa46368343068e073417382e511ba2aec12c8c3b21c6186c3018c4f8016078a61dcd2d21de327255dd0e51b8236b40fe8c9d11bb01540c88170915b0e4c072869905aa0f7c1548c6d0d721b2c583916516be410458a8b7b207e29823bbd04117011a660a4839301ca0f5416282a90eee1a641b58375210a05cc36f8c4f01be34946948d39064e2d7a442c6690d5a1bc23bbc39302920b1407290d70d320dd46234699872605241d7907a8293052407282d718762aec636866703be36ac34ac69915950a3e0cd8ec1223105261c983d507620fec565839301ca0b443bb8c6d0762404c1ea914703a2301476088850e121c2c147867b0cf215ec1ce907f0de6460434a8148910b0ec46369013228e074444280991a0922161c983b107aa31b48098c051d82039489880b70d222026331916a8eef0e4c1ea83b107f60dac1c980e505a231b41d890130eee0f544048ef50e161fdc33d82950cf20a5c2c3907f0de60d0c760861d0d2a22b461a88852262237404c81d1018233ca404c6cb07251dde1c983d50762039440483fa8eeb0484196469983a22cd2196c69905d106a616d83a9044e0f0c143877f0eea1ddc2b8874d0eda1e2c0d4824505e60cb281fc2db1f730f1481f4809a2ca0b42176c2ed1f7206a21c9cbaf18da2cd41c9880905820f041d083b720660d6c5d29123a2ee0f9a359c3c70d65314e1e58c529f6b0ebc3e04ecd85b21a74766480990122e025c9c54b175520261c983af075220245ce87fd0e963a6c5c98fb514fe0f3453f839318a640b457d4b9387520e4c1d78809173a1ff43a8873b01360ab416290ff15f50e4e636839316691f661eb87d8872745ec1d083c122462b2c0e8835b07ce1e743a6876d15962e4c04c83930d5e456c1245083a1060fe2809d01320ce1bc28d4c4f31b6545ee8918c6d166a2e0456581d1159602646368b3507520ec48198ba5172604d43a8874f0ede1e1412482450cbe0e148bd51a7876233828d2c2db1d99468e1d8903284e709cc1944eaf825e3aba869c75b0f16434a5b0c3c5079a2d828d0c227074e1c6a869c2db06a6434a8cfc7590f060bf28cec35305f9466e2aa84f6a3331db438d82f1048d465e1db8808a32b03942798f391ba9425e84b8c3c97a30edc5e85193869e312a820cc6318da2cd453f8bab16be30f416d834f02aa41028c8c3b70739463e091858c8f3f0d3c3cf4ecd87523b348a7518d89e634ca06cc01700220362849c3e103363b0484986f49ff33fe400ac015001e03728c5cf5b17f146261a9832ca127199484951878ea21cec87f5185875204ac8a58bf8a3070edc3368fd11d79444e889879a9e6f0f1c35986bd02a23cda8c0c5fd003a0ba28bfc557175545f674d881b1dd145ee37883018d3a0c02359c5b50d65427e1d2909ea2f31abc75e51779d6e453a8bac35d220a2fe2819c5a5206545ce23c84d9099d3b3609a8ecca2e30b941a2516f875e0fea8b6c3bb07822d8255dc0e5157545ae38786678b4e199a8b4c4f31a1d459e0608a60a2cb02ec14b8b46a2c71a748ad51618cbe41fa333c6670d5a1bba7dec5a70d221bcc33186671f79457e1c58344a2bb1abc377515b8cbe1bba886c3d922193ee617982ef1f720912176c3a705d92fae36c86f085330b6c14c8beaa2273a6c53f912716bd0a6e889874e811b0a6c04650738e961d3c3c7878520e525ce11b878e85db1d2c3a8878f0ede0e1417682448c8b42c40af864512e545661e68c3ca2af07ac150515585ca0e728a9c61b03c545461c082448fb33a6c40d900d072e3ba23cfc7d90f3e0f9a8a7c3a90b3204d40d2514d87760fa2774c3cd1dd118a61e28628a2971d3c3c282faa07f05542db832d207e06c28a4c7850eb52c1e8a48b0706b62d028a4c35106aa2c52766cecd05f9451e6368b349fa309ac13380411fa1451600b8009016543b68768de6a287010401f8310a2830f7434f50cb9eb62f8a636c6b1076a446c8658c6c8d4b04b463e469f876a41aa2efc6a50bbe1a7a89fc3d117fd44f61d18246986b19e461a513b8006050289cc3b51f161bda614c11b185144de18a8045062544d60608884816b003400180b4a2673e2c37851318032002c058416982d21d2a897c5bd079a06c25e4c3b50d6e169437b4ab5879a2f22503c3cd15691f5e3aa87d693f727ec5a08359140d44b61dd83e6987730ec5c04a7982a2053453c42a383960724151510fa07e0ca2614c311221e0782359c6bd0e091aa616f86b30d5230a20b4c81b02d219c483e41698dd60f1474d881b156a0c9405e878f044a0a9a0b2c16902ca007a895d121225301841505127878a30f2192c3c70b7a1c0419281b0a24b00fc0208316a2470af45655121854e0a843208f60a23f329464c81ff192d447600180dc957702dc55d8d08a237169c3794abb8132026c55d4fed800a01e2046c08d1fd944662d386910cc6424a7c2c14b1f09445e1d183eaa22b1d6c889c543030d43561ec90d4a2233a4c4a9500d8b7a0f3474d881b2019)) (q (ReplayFast.packedGroup 6 0x38f62df8eb0997b30842ec85db1d611ebe65e8e3c8837142420d43358c1e11143d74331866a0cc238ac5e50e291d0631d8f8285ef142420c82f70e8146ee35b813ca357182c8d551b9897e34e28dbc5a123292436024890d1fe946d60cb807e996311640868cb0a3671ebc8d5c02f2355130e2618794a3630f945c251af821a02028d6c677171d2dfe5bf867715c546ae24784168a7b14f4801519587621bca63ac05718e946062ed8534a0bb1c4482e517b8ca2090c330517792ee0aec4ce516fa23e085c1058da8a2d704b414d90f8a2cf030426f8c50a0770ed42d0903aa2c31f543f6515d87aa1c2a768c5c107a606ea308c14d1e320d4c88a41d58c263b42018c0310c2207528adc1fb1c85452e029807a98c30964630480b88e2193a344c48f005e1a247be45df9016177a7b4cf691d1d452615d83e6a28f209482e513b8e222cda89ac1fb197d449689289a309c2269a892c4e709ca2e1a46ec8dd16692ede2d78bb69da33b4420d41f380ae07ca88ec00f227544660d191138faa173a87ec3b10de143be0a683c5049d43b67ad81b0a1d72fe47ad8bbe827b0b7c1b2813ca1d31ac4720480994f220245da50e587be1c22871c63908591976331865ca1a7032c71b50bf8752069284ec05d1de541ee1e58bbaa0e707740ef80030bca3d8282fc59b21d522161db8884835b0f140d650478796411a603c3af180d41061d490be901b0e6c011865f071e09aa20ac40108290a8e151880c904f0f1c4134be987562fa281fc3c715a538ee2d78e3b0ba140d61e083bd07762b727f6c3ab034d3f4e1c483449f2f159c2ab84329c9f003400180b89c7f332c0fe8e3e997b32f4722820319a132f610c8cbc9c7b331c71e82071c9d3ce62d785b10b5629f279ac5af0b6225a2798c3bf177d3c9e05f8f969df71f9c2e94ef598da174a774c5af1e253b9e1d28f129c930eac0d24e41876a1bda412cee710492ede5db85d29c7740d43f24e3387220e241894e2b823e0502714c1f9041e32fa692c1c71a49383e1e08c1c9b83449479a4d51875a3cc265acc9b1bae082c6df4c2f833630ba5f3c3ab17cd319e65a8c669a5b024c693c3a5034d34960e5826699e7164c2c88b6895db164c2c88aec999b18642124cc19d3a445a65dc953167932e61e48adc86130ecc1844c5787560aec5f446ab876a1aac37b4bbb8b5e2eea077c0ef18ad32d68748cb5040a086c65d4cb5a1d233041008cd692c3328c70582171b651cae4b08be312c906be2d8872b035d32ce055801e8a3343b46d645178a32145a078c61f083d039e0788cb31a1e039c6514cb381d603b463b4cb180b231d601d807c98db1d5c0d840f19a6633c40788c7a849f16c412781b0986f0c2c61b4c6b8b561742079c0f318da31ac0ff8217196131b6079821f041232c2635ccb3041638a2079c0f318d607ec1098cb098d739240fe8cd681e738cc7158207196903be0798d0f01de328a079c0f301ea31da18cc397071a0c6262bcdd518ae326a633cc671c76390410f8cb898cf319c66682091989319e10582071ca525fe2f885008683016c02e834092d725ac4bf4c639d8231d41ce4bbd84f609dc6e4497f977a2a1c15e897e92d70b044b54c518b620efc622c5d30eae06ca195c3bb0655310e1e48722987716c41df909c92d70ad415d896a97c316ac2964bd9801a31125dec2b7055e25ba5c6c81b1d3608a416383d71dd12cbe8a78b299eb618a2583c00f0006051a55dcbe31d6e445a147c3e1051d29e62d2915c94b304d4839914e94230f541d78bbc850b0abc14249c183360cf40df4285844e0a1246ec35f144d22b62c091610045203e09a914b229d1e7e16d83a9025633bc8a482fa8eef1a74379477585b646820b1c16303d60d1a34cd05f17c1185630a861d0dd10cb61968a5887270f14869433d815e0e72196ca791381063e1f090d7055205d20a4c015065902be19e877480f30eec3cf40398d3243f40c788ad072600e41ef8c5080731a6487e818f01ca22b40a48393055202bc3bb8ddd0e123144114867b00722d7c03c8dbf05420c9c6c2805b1e4e05e203cd0fd1dee203c6c28dd30a562eaa01cc0e521fa3144636836d144e01a464d80390542014c7f680da80730cdc0f58d851db201e46e980390a5635440958b2e8eef0e4c15486cb0d721dda057d0fd18da0e4c0728dcf160e1b2c35f919511ba28446d5861b03c6001400180af0076036c6848c9b01ce34aa508d0fd03f636fc3fa8d2b22ce0d6c8a348dd9b9e1ba46eb821f042a326c7e98daa8dbb1b7479048ad87261a645da90d718da2c1c87e818f0dbe373a449c00522391a660c7814907260f548b746059fba2f7a20ec0050006036a18eceb11886163216ac12d1651063e0a4839301ca1a6416a83df115a1c2c2bd818f04ae096c37a418f8726039434c82d511ba459445683df0e120a54636831d06ee0ab414b834d16be318c6948d391a4e0c9c0fe8d25031e31ea18ec0e50d320b541c983df115a1c2433d8679052a1c2c2c385850af623748b282a9029208a418e836d1422193420e825704b2096c1ce82e71126181430d89408c0b10dc1c986f901ca3bec2798f391c22383c3028e0a91272f643128892883b0e4c072869905aa0f7c15488dd22ca22b4384829506da193433d8679052e2aec20e82e71e0119360e6801b0022) (ReplayFast.packedGroup 6 0x30c3df4cdb887e112c66d40f3a36e1b948db83b117e617cc009800b01060fe41e883cf1dba2f6c2b2856323be1b840794e3f81fe102c6ff8d310982381271ec56323be245c3b1c7631d6138a605684ae9c1f1b948db4de98dce020a6c1cdb31c5238fa6a2c0211d61350e83e87030b6a220a69fc3e51bd1312e2b289449067158c4194c1989f604b45f6cc190f292f0e069910c97670da47624a698e22383a479c1e91b05239e6258f3091c738c471c82051c5921e61e38c1c909f47bc82048418136446241fc0d3239d103e049811281ff43d420780ff09a6422c87a40ff81fe43d442785a110820e3c37a40ffa1ea03fc43180e9107d218e2fc85eb0b4e19ba429c3bd07d5213e20790f49083168471e483f928a16fc74140ffa1ea103c87a85f90be61a0441f82c7108203fc27685db0212245c3b18e3c81ff08a41ef82c7108203fc15085bf205a1c2c08a89091f22379465e83e51ba921062df80130042168475840ff81fe210241fc013003220fc2d0910701b6441c71e8bed1115210607d8d3f0ac6245a417c3ab0b2a444c0d34763881610245d945fd90d224bc490883f025a417a2c3c5af0b62223a207c0e912890f6e8f0883e827f034c5a340e981d20f8415480e921ae03a41f085c7105600740098a6881d320ac074813f111616b443488f911c604ac30840e9827e03a441583db0552103c44545238b2a488a207c8691212238c49e8f310eb207563a6904082df472c20584091be637fc21d8e0a827f20ac074813f069a0d9c4348909002620ac00e816f081e474478d892f074a45aa09fc0e910560074009813f07b605bc2078869002600740b791d103a9103e205840f0b861b242a241d59212361c1ab88f8827f20ac00e8013055205c45e180e90b5a43342ca85a71f0621a42e787e51d36222c78c882f077e239a074c0e907aa161c16491c101d2161c164808301d20f54415801d00260aa40b88763001604fc2c382c90be60d347b0852303aa2104431885310be2cbc42741d583aa23cc43c88ef1196053c1d4916a83ab07542ca88e302560b6c8c28d4503f2350a2c3c3d50d3e03a441583d50552007400981710ec617e42f986810e1a161c2fe82e9076248da36ec6dd010548de2fc801907f60e741658232905f3c645df88f28ec70f54365836b068a0e2c3b140e98b9620bc27a91e9246e222c2d8882b10d2242441f83d501820aa449e80e91d3615743f2892f0b22173a417c88b0032004c06d882f018247a4699482fa3d248dc445882b003a004c414882f07aa0aa40b88839029e363291bc82b111616c443492150b2a0e94917892e8ec717e42f986cb0d7e0dac6708763068d48ae1ea8bfea39b444c8a7482b9056159c2ab85cb08163e0c2778dff246e24f27ccc409239a37f2741ceb1072a0e3c38586d70de520ae4158f990ace3a0c26d89169f3317e42f991e29d0715842ca85570b5a173c3f3874d1d06249c8a790cf11b13a0e2ca85ad0b9e1f9474d85f90be6222c3148e830d021afc9154e838b2a16b42e787e51d361f9c3a6888b0c523a0c2e787e70e9a1f943e68e9b0ac224bc27d914f11c60db4415856717863b0c0a58e8d0a5e10ac47f4e838ac223bc8a790cf119520ae41592391f320f842e385670b9613d40dd81911d0533762218cdc9d0720fc48b84df08563a0a91cc6db17693e662ab893c9a7f102c2048dff1be610f4651482b8032004c06d85670b9613d42ab840b127a34fc4158f9910f534fe2b385cb09ea159c41f840b0182137c69f92378856245a741c40b081239e46728e82a01f43e4096900ea42b00740058409081e16943579214a46b1d5c79852339e1e0fa2883c19b220d2ece5d98bb8a4630e94917c5cf0faa43e2291c01d0016102420783710dca1b7c09f8522a45b0f84154522b9e2e22ea291c5230af64572914c7571e2d1f8e2ca87e2a44f07f46d95225825e1842911c5cf0faa41023abc7570b9d48861e490eaa43f05448b5521d86b2074416d9184a43707446a652198256061a90bcf1708f2032c26b8e36a3c72d1c8f180baa42b3c6c909c13f0a4538be0e882bb1c5d33d60508cf48f97453c3e5850ea42301bc0c5520f856248361138c71819631c2905c6b91fc5482600e800b028e158409f52079eb6453a902c2df240130b62dd84fb185a3cc28f9c3ad23e5480e1f090aaa4031ac48ffc3b506292f0e16f83db178547f66f18c9d0886379a8fdc43d194947e664e8de1087a378a8fbc40d081219b40568ecea3eb3adc0d251f385be0d8c18a51c38e9a470a8f8c3d320d547362058e09239a10ec70d51ef8faa17528f6c3cb1c7547ae65781fd1b9945ce8b987ad0e9547a626f883ea3cf13942e951e58b5e417288cc12d2231478e0698680a3af1684206840f0336475a8f0c88b017e23128efc013001601fa7fdc3d31ff547761b78d50a3b70f946e951d99bc20f946e851d78b8216328eac3dd2155474e48487111295474647c81d5829a05444414035806a075277ac5b1078a3bd28e7c3dd1d3d47268e48cbca39b10dc2f985eb0c9d472e2058409239637c421f8df4a39710e42228e00a393102c2048dfd08723822672c44919c9471e0e181c50e3532f665e8e12a38b1d3c3e4850ca3871f9c8df51c1875a0fea8dfc5ad0ba146f61e083e89f07135c490482b89be20aa544c7551511)))) (q (q (q (ReplayFast.packedGroup 6 0x2c79943ff80160ffa301c00b0c05007e005801e9133170c36487069117040c7df48838ab2050a259d04f0966108243fc03d084121b61a7914c80fb0b1c03e484980ae3dea41cc17f13c626e40aa89ea906f46843ce483380ae46d2417caf90cee2eb2415d1ad15d50fbe26f83ee834704b40d1434180160f5c11482df053a0cbc0cf880d2286007c1a091568fb30e5c1c683108493074412447978016029c65945f39b0e32740be8d528bd70aec55e4587801618843be440b800e3d1a13ac4db170d05be65a816f194a080c6e3416f843a081464c401386b60aec1f6400b82de2514005882b002503fe0928e8e81e7411c74c8f1681b70ab41a687d88027004c43689168027004c00585571212252c0b789450e22036c07f85d50fca206c079827511f22e3446242759212252c0b78945103609d48f240f3921205bc4a2894b0e2203fc2ea87f10f4a03ca13ac6bd127903fe0b7882e81e7252c48483c102de251438888b301d30aec88b40db81d2222a00cc2bf222d004e0b7894509b603cc07f800b0aae03a4441840b0026006406d842b1a6103fe074800b0ac221fc2ab888309f605bc4a2894b12121c441e085d50fca206c6a187e7098a42ea079c16f128a24244a587110baa1f9400585610aae24244a583c11d3603a40b789450b0e06cc388881b1a861bac60984c5106e20e42c8909081d320cc07480f302de25148e9816f128a002c2ab88490b2a17443f2881b12121f9c3a687f10f4a252c82e86b907821c0c37583a51a3e3a3c0d383eb069a049404982ad01fe0f640af83451fc60b641c583970f2e08e413a82651132453c45442758bd6313a07fc9090f4a0f041d283eb055a347c1a686eb01fe17cc493914f1182480416c8391072e1e5c13a893d12a6317c45d48c191b2254c465488f8452103243dc0d3216121b62b3800a9067158400544c38b6a1bac27d85910b9a1f9440d87cd0dfe130c29640e981d2002a26ec09b22d105be2b2800a81d303a4625400b81e6002c0b7894501d2474a0b7c16f0026006426e8e3d0bb624848eb80da89bb05bc00980190bb2170406d89208017002c4a28cbd09ba002c4a291c902de20ca26ec00b128a158c26e891690bf175442ac7e51053206c823401d8b2a2f1c7878d1e801703cc00e800b242a05044148855120604b46b0482981d2252c1d2801d001648540a0859502de16bc1e08bc71e221f9c3f8874d0f4a217c68f886d058220a2436c34d074a43e41ab88d5240a23ba434ce910fcd216e06983dd0ec708a416382a68c030e841ae83e88bf304b4724440d87ba406a204c7d5178d0c762e2883e82df05bc4a280e901e6474c7cc840882df475c2048551003a004c0b8831d0b4210342ec816f0dce1b6c37086f307160e241a2840902de1b6c5de894b127a1af447c440d80261d8c2ee8109021a351218ec0ff0c0217e42f985eb081a16fc3868707072a0c7436d85db02dd102607980ff003a004c20489450ac615442ac88ff10b6245448884fb23ae21ec0b883bf029e2f046c886b91b2a1bec48c84b18b7e1c1a204c9090812245c2ae85950962155407485870ba21f943f38e9b0e9a21a443688c123ee420c497486d911e3cc449f44b181d203cc8e94409896215ec2d48917081203a42ca80f310da474c2e8486d81d2157449a886d0fce3ac63a690fa8813165420684090e223ac427484af012617443f3874d1a4d3ac62ae859511831c447c185d30fce1d3443490fb125d12c641f819b01d203cc75885a70b4a474c2d691070fca1f9c40d874d096243ec49a90471181441e2ca8f830ba5347e1d291bc9243248407f8d1e921303cc48450f3994637940c18d58977b03fc2058e071c420f6e25e8e1081fb02f45de40f3a20e43cc07e83db059603cc4a2888b0b6247448ef894b203a469c43488f90eae33ba8efc0fd14220f6a8e8c0f30b2a2512462d0471189441e1ed80fd01e625148fb8f82a1e70f6c60380fca0db41b487945fd8b8e3c1a1edd10707b603f407989452346465c2ca85fd0e9a473e3f385ad0b9d441e07991e912890f6e45180fd07b60b1488343db918a03cc4a291e901e62514074888b0792161c1ed81b31d361f948e5c5950b9d3b761e78edc977b2ef46615131829a3bd2883c0fd075e338407f85f307a208a462f47098b5e479a07ed1a30e1203f449747098e1221a207ec0f3128a165407e84d30b5a173c3f3874d210543d616491a6a10743e41d588b29dff0eac87c4edd86c63f8a42fd041229e217a741c3cd177d38fe65b81fd042e392a6f4d1eb1b790cce199839c924f24d4493895311dd218e8418082909316bc2d5893e8e13159c38480fd01e613d2384c0fd203a04342f5801d00260ec44a8837517fe228c1c8910924121ac477f468987aa1c2207ec0fd116512c64369047109103f634484b12262024c43180f3128a102c20485950b5a3fb43a687e71c7e3a0c23a8de901fa2482741c0fb124138fe07985cf1289347e71f8e0d098e34ca490c0ff1c7e12f425f8d3690c7245c2f985eb0c9e05ba258c40d081212bc43184b0905f136c4a246898bd6002c741868903c236ca344c5f90bd619bc741800b003202e43448d1f12420284459468981fe17e42f5866f20fe15ec7838e8301e625144a588b30b5e090c417460b8c161a22741c0f31f0625123dfc3cb0cee) (ReplayFast.packedGroup 6 0xe947b4491b909600e2487c2b301861f8a47dd0a51139212e42589049137026444d4835906a221a476c3c111d91ff61d487fc91db1c4477448c787820ef446346878a0240420a3c5150a6d02ce0048017055a051c3438925016510ce81d8432828f072c0e382ad028e1a1c1db8264828f072c0e383b104ca051a475c19b121d23960e48d0919862f2a46dc4e51239234e43980bf1d7123461d2859b0349232604c809b114122fe36f86d7062d22f63388c70917317040dd42419b6e344c1208d05047e342245bc5b11e3122d615883e69087066c42148a7874a441487d486f8b5e1c0a42bc6df1769212e3888946908f02640d0484387c23b02343c90510ae20ea0a3d03d028d17e60e481c71c62456c72a4147927a0f4c4438147127a0f544a34147828e24f41e885f9112240741e783d1117222dc423814d0d0e1d648974687879e0f4445c835305b60e9c3c1812b05f917e6343874d127a0f3c453901d08661d348d185f911b6453c49445f98e9a1bac49e83b9108617e43ba88d28bf3164443785f91095229e46491a3229e23b2343c93d077216f43ac81b307a20f542fd85f503921a1c07e48978cee032c83748738b623c9a14cc81f208d051e34e8009002e24f41c486f30b4e02e42c7801b2346051c1e883cf07aa0f4c1dc88430532239447d88c7124624c41d382db044e407c05081350e962f4c3c74299803600240a3829910e6232446880a11fda1d2c74d901d19de212a14cc3a70dd6225c45f88ed1236089c14c4897874e1bac0e38897117223ac113901f014204d43a5902119ed225e1d386eb038e0b6c43788bd229e04d4050874b19ee25cc67c486f85b60e9c37582270f1e1d2c8a74843927a0f3c1ea83d3116a225c437889b114e453c3a58e9b19de407442143f586e20fd249ec1cb039a0ec4456839c91c707240e388e2924b19b41db8d24922713ec3e5490f87a60ec476049018bf617d42f685ff128123360dd83dd01b921f66fc8df1098e34ba432c56309e121768b7911f1b8e07f46da4857857e22ba40ec1c9039a207241ac83b017e230a416c6bd1f711a9635e901a8867159443285650ab215442b188350d4a20b42f68009084a17fc00d8501028a168409680110bea10cc2fd80171aaa355c5fe84391ab2176482d482d8012006c0a281c7119a215c489812f09f620b41d487cb1a9a0bd480748318b6e053c61a482d90ae2334004801b028a04bc0e481c71a9a07f46a746a58ab200242b1801b0aca0514008807b0d4a215c49e883100d231f2352c565003615642b18009002201ec41a85f50aa210cc2f68425028a071c352884b026a20b2352c1c70d4a04bc416c82d1aae10f46aa482d990a320c63f843b19121b9c3708c8105ea322a352c82d00d61a9241ac5590bfe006c2a88501001215940a285630b4200440e3885d11a6243c492887d03361704146858d12020d746a4807b106a01ac65586e5193935262fd80171f3211fa492c90f124a234c42e80110bea10cc004801b028a06ac0a78171025610ac6a44f218012005c0589197228921c638d88709b7f0ea48ba43f381ca3c841f9902906d6227416082d71b7d0fce1f98f2101ca40a60048017016207240e38d051a0e07ec68543f39e4203948148bd5057a36fc1f982d6a0530394004801701611a661df86989e4302644574db7848236dc11e8dd88483090c1208daa9b8b489c6e243f3879e0fcc7604dbf839236fc0e38dab03923c840fe8ed51935406e16d91889fe70d3c8d24fbf89b6268a7dec5cb1fe628626cdcfbd1926366c0c18d4a9f7b3ef464381811ad53ef60bf817d19a93e6e153877d05412fce26b8964851b0f4c2e08ddb1da22fd40cd83b117e61eec1fc828d06653e662e089089f070ef41588aba9e8f0f7440a4f33a2e61ff2795cf630e951976118865c9e1f16b448b4eb387820ef45b1813f15b53a8661e84df215d3a660a7824e904b20948234e9187ba034c0db4e3d89f641526c3c3ff0e15351636f8c4e9a87468c5aa4d318b56245a65ec5ab0fce245a37fcf1b16a912e637584b9097a1e4440f86fe978f16545e34cb5a1b6001c4094cb38132092c8594c99874a02648148fec98e71c4430049eb8e2227aa631c22918c531b61148763058e318e1508ebf0b0e099262fc5b71e62053c27d875b0e4a3166215852e989f16fc8ae4c4b874a47d468f4c1d8cee3072005c5c1102a002c0dd4c2d8dd630b261ac3bf182744540d84bf19ec62b6a5e0c5bf0b421c2c1ff870c977b434c78b49eb87822eea3e5c599026a1f2a4a5c14f220109863e4875a84ab0954130839c90730bcc41c49458de615ec2c0870b1d821c3a49fc62f0c0e10ec3254089811200fc005493d8256233249ac3b50d6244ca497c3ad20f1249e15f8c59213524861db8bd1110a1bd4332860287ff18f437a865307fd05de36581769233017c77540ed9c2234e40768cac922f16442e8491587c23aca488c4fb0b5614ba484c59f09d61772481c5b118da173a14ac641052a0cc40f848ff8caa022c23f400b80163a82404c00b10111aae00586aa91f3002c631416580160592477c00b1f3523660058fbc8d53002c35448d5801630d2465c00b1e5523160058c728547002c151470f80161c3a3bec00b0ef91b3e00586ce9183002c5f848bb801642f2052c00b014922ce00590369153)) (q (ReplayFast.packedGroup 6 0x946fd84711efe387c2478243006a00c46ee403588e200946fd91af10160db430b8ded1c4a0bcc28480348063090c0128dfb091e00cc14f87370eca1b840188e248523086468b80251bf6307c7e58dbb0c26015c31d80451abe3dac3fa8ddd1c420a4470884711efe387c2478f7d10063bb4370841b1c490a4625e8290843300dc10c80fb08e63eaa10ccd39006e015c10c82918862381a10cc05708e646d460f8fcb1b7637b41068ddd098e3ea471041f983f234e209ec2191bb901f63718e24808b1b9c0228849195a37b431d821317ae36ea022c04508b6381a022c045213a01f2022c849195a01146f6407d88da1152022cc1f042608646dd8ddd008a3f248a98291060e3aa2024ce112372381a012c049004a11a46564025804a01f47ab8e1880fb082c6e5807d1c0e0f6c708813d00ba46e21edc461009104f609e821d1bb9083e023851d031a046a09ec13d100e388209ec07d1c0e012423083da80fb1144024c025008e147438c8667084900960128e19041e37740248ded08d6087c10a8209195a36ec6e5803d1e96238c313853903c2078c02b825700fa04f461f446b809237b40128e1908d2243a09bc62f08d6381a024c20f1bba307c09b8dcb0a0636ec02486271fbe3fd47f081e11c0e01741288d39052b0a540fc4503826e372c2818cad004a085c70c4503807a11a44194137804a386475d8049041e37740128e19041632b42348f29032e01fc8d78d3900b204da235c6310c56372c7108065100d11568dc8e1088a73b6c6e5420f804a386422a8dbb0092114c1078d3900a611a4233c21b08d5114e2298cac841f083c6dd8455804a084470c420f8c4e012460f8453195a115402b890d041e3f1222ac0251c3208146e54453804a087470c420f9c0e19040fc4025804a119c69c86191f02114c7108203898e381a0fcc4c71c4104de70384bf1c2100966af820f00b6014c02e8d93195a372c0be8119004a07e46dd82031bba000c8a982eb1f9208d45ed8e1f08ce3d4429c8eef11be389428184811c42182409b8f6d0ffe1cfa107c20f1b76012423385391dde146c71284551bba307c7e38dcb0402080c656846ba36a37b222ac4810a062f6c46f8fc922a6387c710823505d6182432886610bbe2002107c1f91b963dac6ee8455041e32b20fcc1f91bba2474029810108d524760fe8cac92371b9c6f649158dc23892487c21f195924067d488ff9c42117423783db1c0d23ee2cc81350a1d23d61ac921091d7000c77544a18846109425084970a2a1632472c007000605d2191c119064605fc0ab48e380763f6246fc63517ad236e0ce80a5101907ae1eb82c7218207aa464d161208107ae1eb8229054207ac1db88c9014a06748aa48c9876e0f5c114880d1de231b2463c3a51e2122be1c88373240122b61a78c4a8d530d9c35448ab89be243a450c5c7122909d626b8274834716640d1489d875a47c220dc0330835226e2228ce4909311cc42442f9876a46ea018c2f90061127e24f88fe88b31164755484b87863a9a41dc3ab14b1209e1d3919885db0eac176481d9bb62d62141c3c30505105601984148d530f5c354479f8b6a209a39cc3530f3d01e61d080788dbb0f2c7514681876e424a33fc3b107aa19366c38f0680330efc00c43f387aa0aa21f8d2330ba109ee7b187e4839b0edc3368ee481c70ab40714179940e09ec83e40fd81fa330c69b82791a51038e00881c9038e37346de81f91bbd03760e488e301ba390c0ff8e6281bb07e41088e4a80370ec400881cb039a006c610839c803700243db85fb0bea0f5433f83cf1186251c47a81e90022072433b8e4c802300242fd85f50392071c00889050f6e230c00d83d5079e251c33f88f503d237246d486fb1b961b740e682cb07e222bc49a81d111bd006e008893d120900462fd85f50bda17fc008801788662502008c3e3109600241f988870392004400b80dd0d7e23d400d88c301c6032c0f48d2880370f7c74589390b2a006a06ec00907e617ec2fa81c90d020f7c15489390b2a006c36580dc80370e9444381cb0022006c0e681c702f223d431481550eb230046c0874d073a069c1db83b5115e237c11e80d887e717ec2fa91e281bb20741b6864c81b30efc8c986288013002441d40b39d76372a004c8ad0396036406e83dd039a066c1ce83b707e603941cf889d0166165400488fb0e72069c421c74d0fce0fba39cc5951136137c058c3bb0b5a3c4a004c0e50012005c0e580d901ba0f740e6819b073a0edc05888ad086602cc48d91651086342206ec89d01ca22b405980dd110e0efc1d290970e723a8241ac6b11d790376456890481b3039406e80d91e4220d4678884381361ce604c891c81bb039445680b30bf617d400880170e7203743408b4710863af435786b11141210e0728009002e0b4c05888e48e73227407288ad086602cc46d88ab10862d1c1db80bd0fc61ce2455c89d01ca22b405988ab118e2412455c84b11b624142ca83a511da248a450c8ad113a0394059884b120a237c49583a5118e04d47b4489d88662402448c34f17d11ce646488ab1122228444e84e505721ce484048ad91d60ec41e888ad1d8123ae21985fb0bea17b42ff894111d6221c47588c301ca036443980bf0eb21d348598f2119e2026c48ec91d232e22ba469c09b11a5248e84f8922924b) (ReplayFast.packedGroup 6 0x11be83e846d8982281a231c463120d10de2038403086d118e2b2846288d705543148f030a5d11a61828ff088c7156423144679faa1432231c86708bf115c49644178b6e105c7818f3088b70e941ae8f8717f1115e200840708ab166409691c521f5114e16f90d4886f0c143e7852e83270ec41e98ed107f2064c2a7828c8867101c20285790ec206c2218c2b9213d106e1df8419874a425a20bc4070806053c29744158d3a46da0c5c06906be062a1ffc3b50d6242e21edc0c3018229021a0c5ad0f361e8c3d68799099e15bc2e7433581ea06fa190c3c10dd6089c1d1887082f33a6c40d8178861b0b7c8ff426f84de15bc3df425f84be0c2e3ea87fc860f2fe4870901a860b1014203879085ef37846f3843b1bc50aae2d086e50dbe1bcc1c48ffc852b017c3f742938b421bda148c4a301e10a2e2d785b114ed09be1e584df1839097e2c9870884b30e8c476420387aa0ec42d3820284670dc48d18142843b041c117809084370f7c1638eca8433034c1524215842a04ac09a8a0e842b279c0968b1a8067187432a801e80130024019420d8012236a101c0090c990806004867e8113002404441f980120ffa0fac0091241002e004800a83e300245e041e180120d020eec0090f2d072e0048808839300243554165801205920e3c00911dd04f600488d8826f002435441138012235207ac009119503b6004870e81d7002436740e38012230206ec0091175029600480a481b30024459401f8012180a008c01f001300440718008816b19dc906404d86c2315a004c00901ba1b9c2fc401b874223b200bc1352435002600d85fb0bea17b42ff8017120a0044156800911860ef40594009920a004415685fb0bea07240e58009009a0aac33e80b3077e2d1c44340b38b2a0e94043c5ad1e2101361d283b907be0fac3d187990099002600880090392071c0808de880fb0dcc49a40658742036202ec35b18ad013e0508f8d17c5013621985fb0bea17b42ff8941178e251a024c6db1c7e32dc716820b1c71011629b858c806b0f748c8403387622362016c5a70ded00a608c80510e2500960128dfb005a38640148437087611142248e071c2232b40198ddd1db632c40594033805a38640128dfb00521124656843b1c0e016421b804e805300cc70f8035005232b201ac0451b9600b470c8c1f043a087c10b8ddd1bda01346dd40298066387c014803511fd01160168e19041607fc1028cad1b762f946ee4035805a386401a8ddd008a372c10581ff195a2f946dd4045806a37740168e19183e01140268fa91b76085c6564035805a386460f821d040a084410d8cad1b9636ec6f6803b08c607d2019c02d1c3200946fd80331bba08741028211043632b46e58dbb1bda00d468b80870c1634e43fa8e20806b00a460f825f03ea388401a845d1c0d00d601484bd08de3842019c029005a38640198dcb041607fc1048cad1b7637b401d819708ba11bc3ed8048806700a40128dfb005a38643038045006600d46dd8217195a015c0cb826f08de345c19a8e10806700a402280251bf600b470c8607183e00cc4038e210c563f8402091b31a2d01160168e191bda24044874033805a386460f800d0006017402b80651a7232b4703821f1bda3f7c0198251052900ce7ef81dd03c20c142f285e7051607c41198330805300946fd802d1c32181c60f8033195a00a410e821f0416085c6ee8ded1b9636ec01a80451c22013470f864b0ff21ea414991ab0902345c0208259021602d47f0404d8c42096c5ed81df000a000c18583051f120a2c2f78233066207ba022c04d1c0e00b470c821d1bba00d40128dfb0052181c19a893f1a2e1fe402287a91e3e387a026c02d1c32087c6f6821d1bba00d410b8dbb0416372c0128dfb0c0e307c22b825f066a345a022c02d1c32085c19c8dba806b00b409b8e1880670134703802d1c3200cc6dd8211042a01146ee4033809a381c0198dcb00ae00b470c803b006a119c6ee403598ea00ec3ee8034809f0844233803b1b7501362298033805a38640198dbb007608246f6804d1c0e01648da404d805a38641028ddd041201166f68f551e5200d60868454806700b40ff8e188063064465a402d805a372c0188dbb0dce07ec6f640318dce00c46568fd71b2601146af8119004a37ec01980351bda05fc17b8914808b00c46568fd71b2611cc8008035005a372c18681951bda0d1c040832113e60d841008b390596377201ac437006232b401a8dbb0076011470380590c723e5c03f4045806232b401a8dbb0076186c21b80251bf610e47088f81111607e201ac6e71bda00b40fd8dca8063246c01682071b9500b6018802d195a18ec3738ded042636ec2368bd680633844016804f006a37b4656813d008a357c0128dfb005a32b47088447009e00d46f682131b7600c40198f6b18c234e468b804d010a122c03887310f52105c2f08414809f384465680f501da3dac6ee4035805a32b47ac8d93009e00946fd8447006201146af803300e21cc43d4841900f900c60168cad008a357c0c1817d1bda3d646c9402d804a37ec0228d5f006618ec60f8fcb21b236ec10c8d17052234e404280311c22122c07580351bba3ea4710802d0146090c70f8bdd08be080a016c48b0c261cdc39a88030f5645ec0168e1f086e2f7201ac2ad0226083476a8dec8063))) (q (q (ReplayFast.packedGroup 6 0x189c26f8b7d08361e5c56387e3017a03045a38a7a88371f7420d46278eca2df457c862715f2465c3878b988f8b02ec5da86670f891f7644280bb0f8a2ed23edc88503ea2f4408986c721c9055e0ab87438e8600023e7c7b3158e2eb41e0859519311f1636081128d2f1a5c09185008837465c53d841b17311f0e1b38fce8f7f19a4332801e8f671c445d647b195f22e6439f8a7a8f2f1e5c56347a9856e2be23cbc2bf16f91d9657c82b916f91d861d481a68e7f139446947378e2209ba288c69d0a2118c61de86308e630b148ee47218182030c51e471d9eb642ca1cec25104ae0e72389c09b01322ae2387d0810136461a325c4d90182192a384c3c107762d72371c3c1077e29f22ffc3bf0bfd115e8238bac860b115c2124029860a00a2000c30500011b3e18287208d570c1438945e3860a178a354c3050e391a661e883af04523d9c762467f9e2e2be2330c5631715194604d8b988c9b04ac0968b268c973ae4503463187762b621bdcaf9175a0ae44764287877a1f943f887730f4a0dec143462f857e09620bac32f053a05d2315c0e1105e388a313c8ab158d0ba67ee89c1002a0ba230ec4e51731181e8208b3084df137c13745ff8776295a2fdc3d520d517b65fc8b048ad3053448145338716191228dc0cb0db9142e1ea87ba8a130f443dd43fd8cee135c1fe45078cbe013a139c7590eb61c6c3c58272892316bc26b846d88f23c5c06586771c6d0e4e1c98f1888af001c280428d8b820f4c1d8906d05190486090844c88a30f041d1904705623a52226c06102e910de35a88c5086b18f47ae86328867135c20bc67714d110561df82b119823c5a203c0df1a750c961e686eb1d36206c192878e880b164c82c44039d36206c2364401858a0f3e1b88d50860b142c200892d060a115c43384052406100c35c8401079e105449d84331259100e5da8404880310141e78401080629e42d281cb01762ed491686810ca61b1c337861f086a39f2182c305120d10162488888860b1244444830507aa171c0dd83cf080610dc8ae4305882e0c1424888a311190c161e784150b2a101c2028509060a113426085a91f6d0c1620a85ad0a120f3c20a8595060a101c20184051f6e141c634845107e615a2284c417079e105443591a3126604b42d685088a17105c4a44491882a0f3c2ca8c230bd911ae1db9197083e03c431186f088bf188c20f444d8b4a0f3c20091950a36319220bc4150b5e0f3c2ca8407080a1bac7db43cf879e105c3aa8949082a165420384050dd616bc2bc4417882e468c49683cf1292453c20b84150b2a100420384050dd616bc3ca87b311c218cc866865f0b4e247c5f1849109ca22c441e82cb0a1640740968866882f0f3c20b84150bfe242a21aced9086a017c2c543cf889a105c20a8595080e100c202890707e624ec2d5845f0d7211ac44483cf0a661f3c8d188a30e9a1e44496886706fa43e2235c4150b56101c201860688bf105420b890707e624ec2d5844d176a11ac444444d882e23dc36587f7080e0ffc48388e1232a468c34e87cb12590b9e1738bce882f113420a8711082e155c433444d889a10543888407080624ec49689490b56117c47090cd0c660ffc2d388f7123e11ac4448bb501761ae43298be101da1f3c442874d17c622c222fc415229e04d43a787c90bf5113620a8711082e1584433441788ae187422f8949082a101c2018f1b1276238420b904111121d2c2268bb48c3b25241548389206624b2309c6cd0d86007a305c7151eb910c61de84308c130d7434c460782aa18a478185328c071ae48ae45ff8e22241a236c46d0e0517ee20084070b221432284c401080e14222fcc66d1d7d17d61dd83f08bdb101c20285b11f6d17861e987ba8bbf135c2e7446b880e100c235454f87ba03d40db450b8802101c202859108cd14262c8850d0f8e3c8a283c401080e10146328fb6898316941004469869a2fda186c3670619118e38883e8889b1f3435c8be0886f10d47044433880e100c5f08ed31a6110561828942879f052c7a94305886e0c141e785b708661054226814f10d511362318305079e10cc2db841502aa401c47e44158a1216642318401080e100c29787cf0f8e105428543cf860a0f3c231844d079e118c2848403080a2fd42838ed0889b2234786854f189d0c1623185090802101c37584370b6a16642ef87c5060a1304234850d0a16052c35e8125026a1a74768887723e621d2182c4370b6a1bac2848599060a1d642ef874b08c6158c1e68bbf089a2164314914f11d2418c467444d879a10dc2da86eb0a1216641828759177e177c3e287b1079e118c20084070806113426084690a1a019c0a581550d7204942f68375033110de2a8893a879f0f3c2cc8508886740c423143cf89a616847bb894909a616842ee85c1086617742d485650dd6118c28485e108d210dc1e7836b0f821ae40a5915e8bc31bac2008407080a1f0c23487c90d7a143409688508867118c2a88881086617822f6c4630a12214409a8edd109917862b288608a9f19c435c854e8a0f052c05e85068bbf101c20286eb0b6a1e522a7c407080610142d984c9215a14b2234c407080611a2284c559125910ce1e685bd0dd6101c202857908661d540a68bf911e2235c281c3cf06c641c2260c6eb0b6a10da239c2cb1d2d11c614888110ddd) (ReplayFast.packedGroup 6 0x3742d685930ba61fc43d284331385243e06e890d15be28ec2d889d90b26174c3f28e9b1e321b4c569490d81ba2dbc2d685930ba61f9474d8f1714c5242e2d781c18b260702483cbe317f22a4a39ec2b113a110ce15a8c2a81bb037491684330e222bf406e84330e2248b45cf80dd086648b4388890712151a2e2e7873d0d15242e48585ad0b262b3446a86470cbe29e2485c3bd13a6191c158865f17d218cc85b8800920f1c442d688fd8b261fd451488d5a4622ea23dac3bd0f6910ce916843315de16542d685d30fca206c8238b9e8f6b0ac488b4433a45a03742c985ad20b21f9c3a6843313be43ec2a58af48867164c2d690590fce1d342198a2921f6152c5d44797874a4532345c09d056643fa06ecb6f01ba2b9a282c5af03af0eac3cb41c18142446206eca090b2616b406e8ab10c8e028432f911914f22dda06ed22d01c2282491681c10b5a164c2e792230fca1f9c3da8b170b2613fc35890cd0c66232c2be857f0cbe41245fd802f012603720e0c6771709037636687ad08f216b411a85930b8a172c36c84c9017a10a42a2855502ce13bc06e8c6f1d0e3a240eb87950d1636cc28281c0865304b4588427d84fa0ca2390c4d713310c3e5d882bf151901b6390902d0aae152c39083f300da0ebc2e5919709e6218c46a89ab07a6227418783f90466356246ac967130626cc24889a6913f371465146d98b5a40ba361c14b1205184e61b82648a33165488c446b8af63d32104c57d0a8901b6390902d0aaa22141048f9f0b96155c104889f0aaa465c036912509ee02042a5846b110a201c3098081028608546be8d6b043e321a104c555232e1c842e58557075e01b4041912509ee020428c86e10de2096c1048db28c2718cc35886650c261ba228cc5550aae01b4040910a80db155c2aa85cb0e4202042a59197075e0dac1b884650dca08cc10986e70afa15ec37884f7224a1464036889f11aa07ba036d1250b9613dc0408d8304c623f4034806d141a085467f451984b62582109c6c30d9a1b644834209841233540fe8e468413084c89a41fb8a3207ec10490de83f736d40fd8dc6920f1efc3784905830231f2480c5e911ff17c43274767833a1d9a3abc5b10eae21ca47ecccb197e081467548f784d6188413248f189ca2bba477cf2b229d23a62ca91cc91c30b6c095919c892704bc24985ce908327fc7f98a1e8f2f1654917478785f61e1c3f847218f2e1c844ce91970e22269c4d985c3245a425436489671306218c3f0c47901961f82390d1970fea1c842ab8cf309be2ddc5b78a090b5a2102428c55516cd1c863cb871110a21c845cf88e10c66197c86448e18f2e1c444288b9f166e0e844708a83077e425a470c7970e2221442d68b9f17521c8426f88e1013644648ea8a2890a3172c27984df245a425442848e1966e2ea45cf8afd0742453c272809b05720ef43a8874d0e761e7407b83e7017a0d3c8868b62916322c470d48df8b96310246cc0df11b1236e39d87eb07dd236669980c1018628ea46bc6b1062a44dc08d48d580c2151243ac55510e9234e1dd83bd12f9233e7a4811a91971efc31948c38b9613cc4318e1291830f041dd8a5c9087210c69348bb972e04b450d44cb8b5a11e426b84ca9167032c62848538572214a3cbc5550f2d1cce1dd8dbe8d571aac39948b188763822428c0df10a122365bc914f1631222e2d79146911314e4134488796ca453c5864797a32e1e5a01ac229006922065d4867715e921d62e5887490ef453c4c44875a24a440a436c86d10e321c421d91fa90e338042248ca090db37c46fa8443193d1e5e2e591250f2d21ae8fe803d05ed219e187895b02562632431c4d7134d21860658c3a90b316c4622485187b634ca426c2b913bd20f60a68c348e1b1964047847e8c0b1c2c3868fff0c0920ce2728b6e90170f043f287f1156a1e94231445386ce114a404c3c118e5201e73f889b19ba39e2401c3c1079640fa06ec16b01ba22a404848018ffe27fc1a789ee866b0f7419a47ff86ae0d7458547f9874221b2390c5910e411f1617291908f63164c5cf47a98b22164c5ca4797a336384a029c07b1026014c0dc47498b22164c53647218b262e5a1b7c36f0d3e1ac4319901d04b638ca328c4d713510ff61e583fc8c3b0c1481689af232e18743d487b08c3b0c14451861d234626bc8cb85cb06f616543288a23175a2e842d791188c3b26bc2e5919706f613cc39090d70c391c8618289af205a1c8406f8d328c3b0c141ea83b103361f742e38bb501763c543e784350cb60ba2304c46510c5051600780030289124e3a4818a86f718745d5430586f626bc2498b7d060a29ec81d919716622b1c30485651445198633180ea860b2df4249837b135e0c145d683c1232e1e5c56383a3013240ec2b28b31144613661ae812b21890c16249837b176a02ec31e85a10d0217040cd86670ac6072c3e286c101da3d7423d90c3060a14047b28ece89272df41bd89af173211e426c809b2102166c3a887b91862124c32f8a791742104c33047f786ae0d7458247f5876e40ca3f1c12105411f3e44280ec8f67030c79947658b2a459a2fcc0ed21c9106e05b87131a310dee5d589af0836189c5be87cf09be0edc2ca83a5175a16bc476837b0ba60ab43f3874d2102349c5cc80930bf11c3e8a78ba28c4f1ecc5be441b935e)) (q (ReplayFast.packedGroup 6 0xb241e891c1080a164c494c7e70e9a2fe4525491f89ae3e4a48dc0bd0db123d63f287e71d361d3478c826a919705341e28a3691771f943f38e9b0e9a3c644a0489f97f22f8c515484586d64032411c7e50fce3a6c3a68f190f732fe4585461386c6246a1e1c0930c250a161e181e9050911b605e83fc81bb03741f9846c8d9b13944c144ff8faa472a236c46d15de11b406e8afd2346164c4ef8af509fe15144c144ff93be16bc8d1859309fe290485b8c07113a1a2e26b88f489ff277c8d18af50b5e13fc51d8a8c89ff468c57a89df059613fc8d38ad1244a2b6a270cbe309c2444a236c46d0b22164c06e85a5a3462e52236c0dd07e611b22a2c4e5013612560968519034615d42b987510e9e1ee43e484951046143a236c46d0a8a01b43458abf1352037442282270566426c48a874f0e9a197c3e487e720fe43f42e785a50d3a15cc5cb88bb0a1d1a2e06e846d0a8a1b3434591a300da19444e98ac512761ec62d685188d9b11b42a289b28d1713942d6868a8a8b24a42a2846d173d151606e83f308da03743d884d71452227c44e8a8289ff43342bd857d06e213fc35891a307620b2c46591c10d9a0e4437488d70c72151244fca3d0762283c1e985c5180e247c6ed8ffb0f7607bc0809013113d283e5078a4c947b42dc54147b189ae1ec2411c65f104528ee26b81c0946f04b4609424b97c602841254a0f8b5a148a506c4d7222527ce26b852290ab16c490b446d88da215403689a711562af242ac46d0df2037450c83b123462e5442a8abd0f822d3c4f98a71113a19dc070812d028635724f9d1a3172a33bc4a1c7590e9a3bfa42ad1a3172a0b2c6038943234e29c43ad8b4f0a860534096885492870b2c60391a714e233bc5a7446d88da218c236806d0b5e155405b85cb09ee343c2e787d5128523d647a81c10a462a7247acb551656487456144cf94ea124c525446d8aaa133c06e85af0df2172c07084ef09ae173c3f387e90e9a150c23683d30b8a06ec706853f0df60092236c4d70b5e23d423689c291eb468c4f982cb234e12445358a7514b604b447a49f38922248a42ac359030d1dd61e586eb0ee9208e34e90fc8e932fe454b4703922e1f5477f456f875e0b2c67044cf899e215406e854987e62e7a267c85515de16bc06e83cb0cee1c0c411872713de15bc07987491ff602f42a484ce8e93468c3a449ef8cee47b22a4c2750a921ea24f3c06d159927862d689db8faa10124eac677150525ce3f287ad0db125268208ad0925b164c0d5892d13bd251e1c88f8a909f213c51b4943813624d2454c4ef1c2509ae5f18aa683b702943df826b04d208b445481db003d25065f18aa8927f13845c7493d97c628d249acbe312ed194627286509267164c2d785d312571f9c3a6892397c628ca42ac4d71252037442a892b0762248c3e085930b5e174c3f2881b1d3624ca491c5930b5a174c3f28e9b1269215606e89290762248c03680b70b26172c2798d21127616bc2e988550136260a49dc9b3013a2b32491c3d3124524d649a8afc925724ac3f289398b5a101249acf17150524ce4968f17208e2a0a498cadd21de290a496ca4121de2b6a495c81b1d36277c78b9047138924a61f980dc9247247c709492189ca257248fc3fb020a3fea434c17f10d124765ca835722d51c8626f872084270edc10944638782118a187c0e5061d1b6626b86d891c3137c7df48c187522382431c4df10c508ce1ba82328d4b0f1c352401d8e220072362c3bf11811876036861c85cf1b1417345fb875a17ea48dc2c51aa1184e762822907a20b1440683af0c25212e1f0884a897316e425c46a582a21a9248ac3ab196507861d981e0921f16dc91a490d877a0f041df8a4291670ef41df8a4091170eec75940dd81ba155413a484589be19423f0c4df12b11e5e3888b9e8e870f04364c6770b2a38ea2b4c595082f0e941f8432386ae1e5a13ec3c919de053416d83530eb21d6c822871b0f1609f2104c4d716dd037610484170e220c8c57e84170646037436982a907120ee48198aed13be1b24520441795ce0c8e10480dd06461c4420b8a8314522e7c2b487f514f2141c56645698b2616c446a4417882e1d0c2b447b18b6248a23a1c2a9071240cc36983bd0f521b262d889030b9e05343f38eb116a915a636485c30fc2286220bc9c305520e24819874905520e248198a751d62473a191cb6f082e0c8c2488b8488672f8c5594323882e0f2406e83230da60aa41c4903319e610cc2b48b3a88671b242e187e0882f0374531432393762804191849114150c8e2e189bb0d921f82104c4330f620efc2d88417041214942ca85d30fca1f9c3f88e9b0e9a1e940d8874308520c8a3a1c42913c10c8e1df85b113b621142c9888b0ba631443f287e70fe23a6c3a687a503623a3c6938d1f02320144191802b012e1d0a3d8c41701ba2902219cae7082f082406e84170f6203cc2c98a7088530e94747817f18b9105e486820901ba22cc20b8a828413082421986d305520e248198a19169e2e540a685911de9082648784330b62164c2e987e50fce3a6c3a68209178a2454369854b21f62b5a104c915121e10cc1df85b10b26174c3f28e9b0362052c3f887a50f5a170c36486d31132275c33887f908f2275426490cd0852082248ac4330b2622cc487443381ba29c406e8a41121e) (ReplayFast.packedGroup 6 0xf3e35e8bba82cb0d9c3588fdb226e03ac0b28fe287871f9c3a68bf910462932135c3c3079e09ac1fa8b8488af44a40ba43f58b56164c2e887e70e9a0f4c5fc8be3166e2b341d682cb07e909ae1e783c304d616ac2c985d10fca206c4a98b430b56164c2e887e70e9a066c5fc8be309fe2c5c558829d15cd09ae2d585930ba21f9440d895308ae164c2e887e70e9a09ac27f847315b5115e2c985ab0ba21f9c3a6819b17f22f8c22b82c91d223a5c34c8a9c88af16ac2b784ff15190f3e00c8bad00322df400c8457079d11ce16483d3045212521e7c5af0b262d6c26b840510f21f9c417874d05920f3c30344578b5e10143f287e710361d3422b860717c62be43098ac6878700642398bad170a3ce43158a830b2617443f3874d1d32037445d882306f224c41e181a68c573ce454185930ba21f9c3a680dd15fa0b245fc8e97166d11ce00c859308e62df414b8a6288e718ac00c8f390b260a5c26b85cd0fca206c4a9885f08e6283c51c44738b260a5c26b90f5109e11cc499462b80321edc315462f97f2292227fc59309ae209224ac0d322563a4218ec9db17c50a5e1e68e9881bb0f2474c401981ba006450c424987820eec5a841d786ba0c7206ec01903ae03741248711212a2e7a124c01909fe01b40eb85cb01ba152431783dd0b8a3a7c24a82491d16218c27982971baa269c15f8abc849309244d4449589fe00640eb85490c5e42dc24a462f80da25948528a2c83af075c2e584ff00da02dc00c899915560264390916889ff006406e862f212a1e5c27f462f81ba18bc27f801901a644345a7888b06ae229c2a58b94892b16bc2a58495122e2e52317c4ff003229c42a4c3a50b2a16c41df85d107e221a412744ff8032075c5b744dd97f22c3a24ac7e70fe21d343d290fb1a3e0d5c5a5449396e22aac5b485af0e050c761ab8b0083af006450c801901ba124c1f98b9f063a01b42d78abd23462e5443181d6892703741e88019092a13742d789a723461a7c5ca87a9164a218c24944dd87e600645cf44cf934e426c55e44958032152400c80dd07a20b242d791c114e22c948d191a7172a48945a74249a14a2afa0e0cbf9148d059e5fc8eff164102c64e590a312b1006605880190b8a037441f886281ef28a43888a08816302c406e80190b8a20fc03688450b5a13fa058c5cb016203dc0b3806d01ba13cc84a8a3d016e343c04e88f682d30b1c3b180a5076e3b2463140f781ba00642e2883f00da172c27983f3234602dc0b480f70b2609242d7888c82d325dc4d985af038226aa058c0b102ce05a4852895c82d301b44e840f7813a343a058c0b101ba00647458671168e02f42d68973080902c626b849502ce00642c9816901ee279c1d189b3057e02c45b140f78b26443405e89e713660afc04e88db01ed05a624a81670b2616bc2e987f10f4a05a426783a30c5e118c1ab8994899f12542c985af0ba61f9c3a681672102133a24ac16710c612540b3806d016e172c26e488d81361464561449582ce26740b3806d0b26468c446893b092a26b2446c06d0b2616bc2e985778fce1d3449a44cf80da25da124c93b092a2b120b5cbf912d905a685b801882cf00642e2883f01b903a6320857702ce05ac1db8ec903b501363a689408033006402689c2803329640268a2901d201b400c804d01ba172c388892113a228241d883d10d3e27b480981d1235103a60268a290032013406e87110f6e282200cc5b1009a164c0b4824900da24842e987f10f4a03a4505895f0032274a074c5b10ba601b40744249809a28a4026824902d2133c074c7f10f4a0f344e880e9141121165f189d0899f013412487e50fe21e940b480dd171a28244fe8ab51a3d05a602681691242013446f8169945209243f280dd07a20b248be8229072e1f9c3a691a3108a47045f18168849316c42c98fbd0ba508ce15e824882d3271c4e689c9075205a48a7404d81ba4254119888d085208cc026859301ba0f448d1869f12ce139454185af099d08ce06e9095111a013403685cb046613945158a3d013a295605b9168947b2b343888ab0945708cc026806d200a13942d8859311ea173a119c88d009a08cc495c99d11fb1c444d948f7814225bc388897884670134036897701ba0f441d891a3016e0fe434f823310ce33d2446c04d10c6013446f485187ae3cba2efc0cf01a20042172c8f71f35013651580dd05ca4254026842994c61c44541404d81ba425421485df077e1c440268acc8bbf42545c285b115622f8c3a5874f1d36150c78c912f1686052c36887c3162e0d7c095921110a110a684a85b108521c4426b88fc885342542d884290b26177a214c7f5058e16c43f287e71d361d3478c8429111a07845a24429940e2d0c05e81ea85cb28ac1728429125624e2214c5b1147a10143f287e70fe23a6c3a687a5085128f62d884050fce1d345f18ab085cb24e406e9095147a297417286c50fe21e943f3874d074a43ec1f483570a962952172c0dd058e08a41eb83b703d602f40688973041a19c48c88ef11d960b940f681da94bb28f45158a6283c30d9c0f04a3d9456037451e8a59a12a037251ec5b1080a1f943f387f11d361d343d28a3d085310a47464a3d8b621f9474d8f190b262d0c3f3874d0fca0b1c5c681eb17f2034458c820d053928de2d8922494571edc06e4a0f8b5e))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf0e5fc8b0880eb00640248f390b2601d41e1840508662a0c5c28acd17c61d2c3a78e9b0f922efc1c18c1923462ea2219c5930dd610cc214892323461d2c3a7851914e910ce2c98e830eb21d3421991a31e36241a219c74d17c6184c56144058b2610142e787e70e9a10cc49e83b10f8222ea202c5930e7610a48d184048e77053c1e6890287873ce43138ac7076240cc51d8ba080eb006402484d700e90a6e095829a80eb3ce42c9873b078610a48d1840514ee173c3f287e70e9a1f1c03a44058b2629d43098f928787164c0a785cf12061f943f38379079a0f1474d874d0f1a2d141e1840108091e361db90331f6a43e45bc473b9e72189c7da85cf0fca3a6c5ad88b714f50f0e48183cd078518c627287568c5f10ac59c44f9885613e4297460589ae48a2300c1510d7a3ab22f6c78d1d5915de35e894a8a331f2460c44ff928e18ca1e1c3c30b9d101678c8cb9177d06262e5816b89e6218c7094069857628ca024c16b009201a400c83a50b26062486b84050fda1f9c3f8874d0f4a2f8c5fc90fb21a22a4478d8aa2880b101439d85ad0a3106262a4859303121fb43f3874d17c643ec44f8f1b145d06264f0818882d70064034804902d6164c2d585d10fca1f9c3e3874d20821fd474d8f31089a0f843f58457a1f62caa226c07514e905ae2c9844d02d60f8486b87dd0fd618c46df8ace889b1fd41db827102d6066c1f085c721ae02ec5da87eb0fee181431e864d1eba2fac6b6441787c2066c114832f058e034c14e858b089a0a82172c3bd0c0105ae2a48a7a8093012407284e511bd0126024801902d60b9420b85930b5617443f3874d17c60ed42c985ab0ba21f9c3e3874d0fca01d48198aac882f2abc202c9e117c50fd62d585931c7a2dda1becbe312e90b962bb816a83132f8c518416b8092164c00c8189135e16ac2e887e70e9a2f8c0b541898092164c00c818905ca01a400c83338b8e0f846ed8f53168e066c1d885fd17ee023419941898092164c00c818905cb2df42d5837d0ba1062602480190312164c2d585d10fce1f1c3a687e517c601d45fc91a3153106262c985ad0bda10143f381890e9a43d427f41898fca1f9c74d874d0f71012620b82e50aee01a42c980190092264c877896303360f842e38f531bb62f640ba8c4c80930ecc034859300320fd45be85ab0ba21fa42a18b4302a23d4c5ec88e508ae0b1c0fb83590312061c0338125009218bc12887d88c5f171c1f0819b1bb623e2024c3e1033631240248bb488af0f840cd862f0452034c22b47eb87661ac431988850cca2512317c1f70b262df42d585d10fd2150c3178b4306b2062403388572472319a317c15116850fd600c817307ea18bc0a88d948c5f293c0a78d948aef17ec03442e5803218bc17243f58b26135c1fa42e58b260b942d585d10fce1d342bb462fa05a1faa2f6c593080a1f943f38e9b0e9a17b478c862e8fd7006403484170fd61ffc2c985ab0ba21f9c3a69041131d1ffe00c80690fd61ffc60385930b5624a42e847ff8b26037449647eb942226ba3dccf170c5d1e5e16381e0882f105c1ff806885cb164c4f082e4882f164c20b85ab0ba21f9c3a685770ade230a20bc019082d09ee2d8827b080918ae0658c428aef410458b407589f643e40d1812d00e9105e4d789390b261f9c3a6856f05cb2fe4589422b845e2142034c069045613943b185d4845718ac034801904562eb42c985ab0ba21f9c3a6862b17c62b32115c5930456105c5d685ab0ba21f9c3a683b3074a069c87c80930aee0ee41dd90350d8a265c5ab822901a60b1c0cd8bc918aa0b922bbc3a50aed105e3ff87970b5617443f3874d082e0eec3dc47978e121e5a115c5930fd608ac2d5882381fe1742115c54914fa059616f83d90336464411583b31fba05923f5c7eb0b2616ac2e887e70e9a410459b47eb8b262ccc4f08bf88f2f36fc59947638fce1d348404315872e0e3418a473b86462a9234cc367227103fe3f3874d01fe0c32315c069074a16bc2c983c10aef0d841f845198f461e6420240f987420aec0e8913d070a0bea034c06901f22e1220dcc2f06ce195c7528f4e86fb1f9c3a6890684d72f8c4b740f98b2600641358069060a42d42e887e50fce206c3a68953133a417c09280f916860c36358830c81f3097c58b406984d6106c00c89b300d224ec2728bad0b56428c28c91a3158901a64d984e50b2618742d585cf0fd61cec1be8401013601a407c82b715f90df63f3874d0ffa2cda03ac50d06fa01d2239c6bd20ad106e13584d7083611cc2bb85930b5e17443f2881b12a61f9c8518613200a468c55145778b2616bc2bb85d08c271f1c3a6859309f604b40d190bb090e1432239c41b08e6164c34c84e50fda1f943f3881b0e9a254c5fc8995131e184c315469988e6106c34c85af0b2617343f2881b12a61f9c3a687630136068c6a1476388e6106c34c85af0b2617343f3874d0136417c12f81a3024a1c0c1b192048e07468c59546998b5e164c2e687e51036254c34c89950b5e184c291898e8d3316bc2e687e51036254c4ca85230c570ebc4c1898f20f60d8c61786b91f3a1ac461286e900c23bca20dc019083513fe5f18a8a88e716bc2c9801908360a5c2e887e70e9a248c00c841b0b2616bc2e887e51036254c14b8fb514b5106e4d7861d08350fd652f9131167d) (ReplayFast.packedGroup 6 0x406237fc2db10591ade3e8877a8bfb453c1ad8f868adf0ef41a782db106e10d2176c59b01420bb45f4432185620d3c16d83208a631f8c8c8443781762ed40cd843686f7289c1bd91a3143a40ec4f683b10f8215444fe8a23051a137659789c28983168423244698aa20a321bdc37b143228244e88469207605dc4f689fd07760d3c4228be90e960afc1588e9b12ba277c3219095138618a451144b785620192234c9d114122864514903b13da0f0402e44058b36349a1bdd03b209a1abc4f6869d143a453c3a787c90aa223ec27d8a2286130c247e8432384520f5c3e24201940604d44f2411d813602844a740e384aa012400c80e317321654100832307c22ed435c837b074a2d3c0a88357023a45ac59283f59e362e521bdc5951676054408e8b0f1e361fac5b48aab18061f5c77f43238092038c00c8255040216545cc86b7023a10141d28b25169e3c6c48e4201a0ca16a486b8b9907fe29c4592859521d6148c1df8208823b2fe43a7854305360fd459d40e384aa0c8c2e382010b1e13042fe846907620f54024801921ae0dec28c8f15023a1ac431983712382038c3108f4f062e1d9c0a080050006239425b858a823b16ac08e874d0fce124e43185ce86f70064024825508d20c8c2e384c10b9618744d7837b17221c4c3d8432384aa11a45fb83d5009200642ca836b02e6124c2d5869f23460c8a249c61d135e29bc5a680b70e260534681446984aa012400c82532346165429884dd0b5617ec191c6b70646124c14d8a47078a11a460944dd94de16c45a6835909b914c62b786fe89bb29bc5a688cb17210de629885ce86472c041af81d685370d4c0ebc29b17f107061bc85f503ae0ed412a804909ba16ac0e08151219a40cc5da858f0d7231ac3f287f10f9a1e94756832316d115b62b6872c838313742fa81d7076a07040248b3b074a1fb43f3874d21f240cc5a544dd8bea075c1da81c1009200645a68b6b07760d5c45384dc86f317d40e08049003205cc3a483788beb075c2fd825483af17d40e0804900321cec0eb83048e77095439d85c7009217d400c85950982050c3ec8c6b0fce1d3428c811c8fb326bc30e864d0e2602dc68045f58382095402480190e76094c3ec81d78b5623245808b0f0b2a0e940eb85f48fb32d342ca8b230e662daa39dc1c1003205cc024873b0e931adc6ca473b969a29bc5918a3706f2468c5c846b782a2053c529465791e2260226ed0331721070612a90d70381124e095812d1641070612a83ff009200642ca900506f231ac3f287e71d361d345fc81c086f32dac2a48a6e83832c3c79881c084ab012412a8b9e860f0ea41a9916a84ab0124183829704aa012400c8b99169e16bc1e386bd06f215b45dd425580920c1c14b8254880b01245b742978e222dba12ac405060e012414b819b07b213741da82df185e0d9c0b282550926165446b920b13d51376024859518d61f9c3f8874d0f4a13744048b24860f0064024873b200a2e642ca8b4f02a20f1c35e8307113a2c9212acbc90d6e195c18982551d491cee0248019200a2e648d18a71169e2e541e685768c0f250c741429794e2165414b4473809229c2202c04900322e621bcc95302a211ca0b3c22f002104760b3874880930064024811d0e760de41f08607080a3c6c3f587d90b56164c50647d9a1f62f8c5614405a1ae135c20247b996122b6c3098aa68f1b2b6c0278aa6880b0e942d58523080a2c243fa835702a245ac59546078092006408e873b06f22ed435c80bb0ce20f841f1830521ae2d6c44583570c0e1fac62b8ac68c0f164c3038b310e960c1c3d6814b1236162a1bcc11d0092006439d878d09ae164c48783788f1b29ec2d8878d1e360ffc5d08b5b025a0d5c41e478d8b6227cc598473b87c6189c2d587110b261cec59b8f1b09ae235239dc5ab13e51a2e1ae83a107cd184e158845a890b0d5c21a44679d3a10d61d183bd11690fd61ae921883470d5c90f411d834604742c9801916fa2ac42d5868a815f1f741f080bb176a3d4c21a8bdf015e3f720d1c3b7023a01d400c8b7d0b56068c1f087eb162e082429141a38b56164c5c290330dd62ddc27d812d0c261f9c2e783f50346122c24284668d172f8c3a687e7078514c629887e48a8b1d2c3e68c02823b006408e80750666094c28cc0bb176a18f42e383b107a6066c86b87eb0f9e1f747ae822d1fba43f47fc89c084a7301c199411d803201d408e91a3076222743e082530b56164c3454253975a2b1c5d084d71215047600c8075180e18742d583d30336164c8d18519080205941b886b10c664704129825b23220c5c08e81250282000c47281ef0a8a13942e787e70e9a417a2a2c983132a0d640f48d968a3316ac28c84e50b26151429187028a3316ac2c989b3131e26ac37590410a460fd63a585190e9d0f0e10485ce86c70f6c4c1407580ea0d8c531801916fa08240a785b10b26173c29189030fca2c5c1c18f1b07e90d8e00c83c300320d8c26b85b10b26173c47a86ff8762419485c86bf0af61ab47af907e889b28345f1436386c60f0e53d84d706f316ac2c985cf0a461f943f38a4b0e9a1f1c78d844c86c71cec5fb859309ae053c2d8834d0b9e240c3f3837907920f143a68363078645ac37f436386c640b44a4473b94221872219ca0d124510162c985cf0fce1d342918be31539)) (q (ReplayFast.packedGroup 6 0x2e741928b34836b06d45d790d714fd06d603e805d076e0b545c18ae5162a2db481986d321720f245ba8b7b0b761a742cb814f01963abc13081b485ab01f402e83b7175e40cc3698bab1e621d643a683a521f22e920c3c17b0286061c16a8d52864b166c6df407d80ba465c02e837b00fa0bee165901c85f316d430041d3874e089c0e9424d8b6a1a9435e81510bd908de19681731a81061e0a1812b1aa5027e0958187013e075a0d4c65f049904ee1e5908880bb04ec02e81a1170104ee09d8baf00ba2e041d88b35046e0dd44a887b70d2a404c5af8afb01c20d440d4423780ba2e048d18ba515962cd41d3813b175e289c097869511ba40145af82db05f61e043b987b715f619dc142413b959601745c083d50756468c1f98ba517562ffc513813b046e29fc1ff814f16be0a061ac916a846f01745c083f31756468c5d28acb0756289c09d88dd14fe053c8b541a186e20ec434f86b109fd04ee1f98332813f15b43a2405d80ba2e74565809f0276068411b8a7f07ba2d7c5d785a7050242ac7488bab02961af415d807906490a062d3832516be289c1ab83dd01a62ebc1e086eb05b605e4156883b174a199c8198a79071a3e6c764840c846f01745ce8acb0b4e04ec0d08b5f046e289c5d78325069e1bfc8bf4237975e16f41e086eb07463c6486687591d362cd43cd82db0d161c6c11b8738834304ec5d783c1013e01745ce85a71596068443d8a2705760ce43ce874d0eda1e0c77f8ba50d5e0be45d2836115962cd40958466834301745ce85a7219a068409d8baf15962cd41ad83c1074615845d2914f0e9a1e748a441a1827601745ce85a71596433453f8a27175e2cd415d835d07820e8c1f3845b0f36166474d8ba51d062e4a0bcc3bb07460f9c0d0879c827701745ce82a3013f01745ce85a7027605e45d786eb219a027a0bcc13b16be2b2c57d8281077a0e8c02e8b9d0b4e0d540bc8a27086a1e740d0832482f301745ce8acb15f604ec5af817914fe171c0cd85a724063d4c0ac841b976a02ec3608bdf0ac243720bcc5a702f20d561a7832482772b2c57d822705020e8c02e8b9d0b4e0d5453f813b175e106c51383bd06721e74866874d0eda1e0c59a835d1dfe04ac5d2846794f2109e32f80f8883719dc37583d9077a42c40af80bd06da1dfc36e82d920150d565658afb050204ec05a8bae86731a2c192d0cd166904ee57d82811596089c09d42f985be1a620d0c12b05b60682176c1e520ce12d203bc07709d20442167cfb30dd1090e1678c0a8477409489e41578b4e198c2eb86ef08221442094c12902ad06863c1874d034a068417d82fd0ae2090c11d882685470f7c33382a3027a0e2c17681130cba007a176c6a71e010a8e2f7867b0bf101761f1848100fa2b2c15182f9175e0f0402e82ed16bd017656583e3090201f415182f9175e0f0402e8b35076a1ac420d863285f30f8c240807d21ae2d7c44582ed86ae315a151cacb17c61d343ce874b1d3629fc1df8bbf17560bb45d782a319de44bc5af814b0da21f0c02e8b3485db1b4c84a8b5f090a2bea16ec57b037d0a061588aca84ff15ec41f422387220e5c1718f9a83a719dc3cf41a98cee38d20bcc4671e2d01f603e8b9c82d30b1c114849480fb01f45c0409788f2074a03ec1a90dd60dec03e83b70b36025c57d8179056a0d341aa835b16be2cd42ab86b102ca0c3417c82df17563e5453f8125174a3f6c18985b709f6109c468874b0f2a18cc12d83391ba2121c684409780fa0f0437c816914fe1fd45d2809716be45fc110c1550d7a44020bcc17915f5074e37584fb0f261aca0bcc2b5074a166c1e083e70f3a1fd43a68ba5034a00a40928b350d620dcc3198f95062e2f6c6e7407d878201f204fcafb15962cd42b78b5e812f0b1c0f581e1017a2cd49038a0680fb2b2c62b805d06aa2cd45af82df00f901c615d8aba80530e942fe4001856a0e942de83c10dd60fac0bc879b0f3a1e8420288d11d36206c3b48097013e44bc0d9907d0e02046402880290cea19cc13f82810d520004397871b064a1a3c2f182dd03a60d6c11182210c9201c2151c3c10dd62b2c57d82270562013c176865f0d3506a60d48b8083930edc11482671d7e0f7c19781d9054619ec33c88c50b02072224ac87b07ba1252356cd3f1bb1086e2b384ee835306a41db8baf0d5a04fc1ef821b14fe2d7c84a90330fd62eac5d28b2f16691ab65d783b706f62bec81980af174a29fc78b87590e9a23448a78125166a22bc3f541699d220f74069815902ba05a22bec3df0af9086e1ef82c704520edc0f580d1041a0c8c77881db03da19ec10d40af876e066c05741a986f62b2c5d781a9027e29fc1df85bb212a0b9c5d58b5f02aa432c0d841a995962bec1588227014204ec5af861514fe2d1c7a98bb5017602f40a586b90d8e19c47ae81a90d3718cc59a4615a1963c5a09dd0d70d7e22f453f4139827204ec008458386b60fb22bec7db0af6423438586790f9d0b9e83286cb0d7e0db42c1857b0cf619e4173801f0d5a185437741c58afa19943df86ed0f9e1a6a0e1cb2917c5030e0e181c50f1d030606180c1136d1f462d085dc8983130404147c585ba00023d8c95b057e27323bdc5b321211cf639e8a088ecf0ed40f84749a03e13ec544473b86aa0d6c4f1472d877a0ad41aa83e682f30f043a5874d02f2) (ReplayFast.packedGroup 6 0x171c8328f1522ba171c1f0819b187208b417442b9812e263c04b82b91156271a15cc1f70b8e038c10182b3812e021c58b41f7812e0acc8cb81f68567025c15c898e8437224c8a540978436025a139c845143108ee85489d0812f021c139889d170a08ec04b84db0511025e2ab85610b2a42d486782b316ee19dc4128297012e2d0a159d0b50c4e2092147c59509f6130c25c852c8513159c5b34273851222741394289810e165444e828e83cf079c144428f93de2e1211bc95313e103361598236810f021c0668ad0839f169c20d40cd810e0a3c0668f5302962d1c05e9203077a02ec5da8b310ce218f435c80af1eba2a7453c82b11e7a073c5954307877a0c1a147c087051e0cb607189ec851f03341f083bd010e169c340828f073e27b42ca82a90396435c5988b2b03461ee20fbc25513d90336043913b010e1d0c59b4087810e03340b281f704360cb2191c25513bd07de07189de82cb155c00c40cd810e0594191823b06722d1c7a981f7019a071c03983732472442a19cc557065b08ec1928af90fda1f9440d8afd12a62b6a191c08706460ed41474323864a0cb419187e70e9a277c87d8af4865b168c86643258e222bf2191c595237d09f65f189ce84770f6416f83650c89021e043821b886e0ed435886f101760a3c305408787c6172c043883504761c4478d8ba90f522e7c12585570c4e16ac26b85cf08f21f943bd821b1829092e07180f68477021c3a188350612155c2b08595106a2ea45cf8bad09f616ac23c8c231f6d021e1f1808704761c4451e90cd0c660e8c15882270b4e197c1258b9e84771d0c2ab856104762b347c187b5172e2e6c13e87a284770dcc35883b5077a00b4566865f0562089c3da89250f3a04943b6823a810f0f8c043827384e603da043c743010d0c260e08a28810f0e942ca8acd0562021a183c2b104c9021e1de808685f300542c542d585a625ac6ef426f8d7a254c80a8c02839f1adc6014165839e187413782f912f620d40b284370b2a2604469897d11fa261436682d485f3073c137898f02ca10dc2ca88fd077a18744ca83cf136509be0e7861d04de2b4441a8165086e23c42ca903515b62bf435e8711176d09be30e826f0b560e9439b8b370176465c33887b3164909be30e883502ca10dc13785950b560bb65cf84e522264202137c3a50e2210c44299111169d073e137898304de073c4c786b1076a0dcc1de83e312d625dc11382ed051e18cc28389a685db0e9447e89b3222e2494375879b024a309c3c742d58d7a2eda137c26f15a20f8c2ca82d5060a16ac54690b30e9a1f9c86685a711e2173a16ac595245a114c5468afd206a1c4464c426f84de0ae64558a9c84fb1e64698426fa19a169c05b86330cbe0ae41f1823705a62af404d8d08846f089c48a41cf87c6073c4f6895d13be21341da823701ee18cc1f0828f0fd6197c50c804f13a108de1de895d219e427c50c41cf87c6066c11b83d904de263c4c190d706ce0b7c1da86b102ca095447e802d12d625dc32f83a30f6a1c5c0e7426f846e09bc38890d7166e09ce867825484df08dc0e090d704e62b441378b3684e7169c1b382df0d6220d489c42658b2a231a11bc265131e0ed411b88fd051e038a132c26116122b441328711188e2cda132c2b906ae0fb43cd87730f1209bc4258b3684c343342d380e2846f433c0e04213877e239a046c19b07c202ec5da8b47011a3d4a106c3c91cb5076e1df8028835b3d14176418782aa443c0d6415b82b645c20b7c2db03d218a40aa910e81d30e2c7d740d1820a2d1a046c08d0679029600280030e3d01f600289a080bb01748cb805d076e03440b7819b00fa08a4163840d01a60f7401a8c5518c60a8419780a9014a190403087bf066a0c242bd8e4080fb05bc02e8c0700ba05bc068807d02f6059407489fb1e3643342c7843721e22e048b68186836b0be480a86b2830f0e948fa83e682df01740b782cb207a03420b7c16f00fa05ec4fd80d1030e05bc0da8f1b00fa29fc5b081db16822dd45c1814d025a16f460941db96be05341d2916b174906d62be805c830f05bc068807d00ba1fd40c38a7f01d205ec4fd8b6116be2e041d283e70f361e7474d874d19de43ec5d3418782f61fd44fd87eb16be0ee40c38a61147e29cc1d290fb1d6e1cb20c3c14d174a04b42dd8c1282df034402e879701a20b7c03e817b00ba0edc3588367061a44dc7ed87f50c66235c0a08665001e03ac3748ef3068d03a65c082b515f5034602e80d10596142402e80d1059601f4603817b2346050c59a91a716be468c095850b01c22ebc0748a3f15e6481c67740e9875229fc1e382db06a61bac0a685bd04fa33bc1c982730df63592068c07d00ba06d411482c701a22c545b6859b0afa2e0c0b781eb16820d4c16d8187081a0f7433882a11e6e03a45bd418794c2462c677416f817a034c530918b140d034659a807d00ba06d42be80d1058e08a40bd816f0336103406983dd006a0a8407481211d2105be5af835702f605bc3fa81430256061c11b8213004a076c37e861114fd076e5408ba7029a0c1a0b7d16d04c1034602e82c704520edc0f583d7019e034410683231de2029400881db04ca00ec0f68ecb0c6a05ba0dacb81166a01f41ae81b502f601743fa8377030d06d65c081b500fa0f045ce8b3515f6166c15a845a84c3))) (q (q (ReplayFast.packedGroup 6 0x28ca062c3c9049e054c39180c50dd6062483d4237846e09862c790cc846f0bac04b862b01fd062635d8260812f062404b8a330b62025c0c482eb024216542e887e50fce1fc474d874d0f4a0dcc35882dd043a0a9c1d28e8f046e04941569201062a0e448be8aa90c52155c56442a785d6048410e82dd0b6216542e887e5012e0e4c55383731d3618a45648aaf156a3b0c86780b7135e1c4c68e4097854e16540c482eb0242087416e83931e7217443f2881b14f62a0c4a98a5a812b1bac1df83ab0b2a16c42e88c3b1c76093c3f287e7101601443a691c7012e0252153c2df05ba0a9a10ec373076a087418641298b62165440585d3077e04a2153c6b105d604841b98595074616c41da85d11e8630ec3f287e7055a02f43a68e4917c604949008317062a0e4417182a7054245f42c3802d173d0b7e17581210b2a16c485485d10fca1f9c74d874d1c922f8c092830d05be3b0c5a186290aae2df216fd0cf134d0b7617581210b960a8c2b3829d84ea22a2135c5af07820992130c5b10ba21f9c3f2824f0e46471c3c780510f8908de36283ea8457026c04c8a2c843b0b7c79d8139033e08aa0c4c18905ba20fa0b3ce9102ba056441f858510f6034c1ee8073038e08740b34189a19e0622117c37d1349078613589988243013c11b8261053a08dc175804f05f60b1c0f0823705d6013c17d82c70452073413081210afa086411789c285f7133c130823705d6013c14ed02d01ee0f7c3f5427d93ea2f8c4e44237876a1ac486786f10cbe038c50c864713a108be4fe90e71451033e00c827d0861029e11780cf08fa029c04841f78bae19f2090cf1b024105d60fb91ca82430484175804f02ea433c00c823701a60f74125858b0176435c5da8efd0226239408d86330c4222fa0bad0cf05d6013c09080e3053a03dc8b285cb053a0bac02782fb219e038c1f6801901ae048407b84f302e90bee175804f07ba3a7c16ec57b21990a761759141009d09fe85381a4846f0dc449741219e36048210cc1c10032288a090c2eb009e433c0e0812104323ef416385ad0b2a0bea10cd0cf03820fb410c861d05d6013c200812103360a7486785ad055a10dc0e085950ba61f9440d8237074a3b9c476846c8433433c2e584f303820fb42d681c108cd0486175804f099e433c10c83dd033608a41d98c5501a6223c63180a9053a006420b82a10c8219f47ee832f0242153a118c47f231d0866175804f099e086406983b5185e12d210cc2eb009e133c09f84cf05ba433c35882eb009e0d9c06983dd0462179476382191ec23bdc001911d037e0c642bd907721d108c6118866f04fe43a216ec6b105d6013c06983dd071a0e5c89c848505b9139e4ae90a513a1133e86781c10b960fb462044c38b9613d44708e1289731b8418b44b587ba44ac0db449582fe2412242d137185111b61dd89fe846f08dc5054467816e02c408e8d0e82cf059c8904453875616540d242fb8ba60bec3f343ed92421f820bac2eb009e0f740cd8f531baa05d405b8d0f023a17ac5004365858e08a41d9860c856b26cc8528acc850f0dc41f681a0809f013c31986b106e20eb434f8083072238cc89b8bda81db17a42f286d4818303044a6404f809e00042d58123010e114c1b280f7232e1ad431990cd038a0ffc2ca86650af63ef41a680ed0e0e19c42e787e51d36119c15a82870196270a233c9bb0c5227c21b2c0870246114c50483651385114e027883501c5106e2ae81b189b62d9a027c0010b56048c043804f03620f24130873d01ee099450441b184c2270a03ac429064a298c1de8264809f0ed400085ab0246021c86786b107fe038c378865f009e0f2403a81b10eb20bee3a6827280eb05544fe404f937a26ec02789b48003021c0008393083601d417d861c80eb0f8c229848100e9114e867843181c6285a20dc1a1000101d603a8a22880716c479387590e9a133a1f6c2cb01050f3e157920c8003048c00083930c4e2df486786331732197c0278ac7038a0dcc1cfc0e314450006091808707260c145be8a7b219e2e641cf837302f624dc0728f83158e07140008bac873f07045114393a19e05921b2c59510c10d5626d8a6a864b298c1588a328647137c4b3412395a203fe09180ff06de0682174c4e70b9d0ae6366865681ff048c04382b901fd0a7e355829e85730dcc0e282b9064a2b9a15cc373038a165452085b115ce155c57e882315b6439c57c41c58d6243343f58633110a15ec1c88665038a03b437486350e0d03fe0918561010e048c52080ff0c66197c1da86b10de6169c5738325151a2bbc1ff855717c61e345948af881ff2b9c07f855715f103fe2ca8af5077e34c407f824f02aa2b6a159c0991d410a3e3cc85d0825316c4201409587563fb404a81a5005604a2091cad104c2277a04bc4c50ef5021e04380970246228c573428192a61af44108725051d048e04b8ad1012e048c8678322824717ec09141f78faa42ca091c097010e2b9a04bc087012e0ae409141cf8b8e066c0e74123812e0cb417482b30b8e07dc7a9814b07c2376c04b819b20ca063c7838c39180e0234091839f2186168c4f68b0905022caa174c2e90566025c1e989ed04aa0cf61d885a708ca0fe219cc5331f750586236816083ef07dc174c087012e0ae64518b16845b139459241f78572025c0fb82b3075e) (ReplayFast.packedGroup 6 0x3a3c693914f0262049c0428161114a0a7a0b0c5b1060e2d541738af482b7012c015801b0b2a04668df87e70fe21d343d2914f002628ba015c15b077e16c424080970b2a099461d85d1049e1f9c028874d1d1e349c08c802b010a058444a829e82c316c418382a30245056e00d80aa827b3a6c40d846e8097012c00d813d00d2165453285d10fce029e3a6809480d3134c03485b1077e165413285d1055a1f9c3a680a680d3006c541806904d504f604b804b09a62c5c00d8595074a02ac2d88f430ba20ab43f3874d081e349a055c0971495029e20787608097012c70940758e9a453c3b090bf145e049453b4073812e2c5a025c01b0b5a012c2ea87e70fe21d343d2807300ea02568a78b7680eb006c486815a80e717543f28e9b02463c5c03a404b8aae029c02580ab012a0584039404b814e155c04a836d07ae0584039804b031a0d141a3838b03da04f20b0c5a70dae199c33086ee812b006c04b80950baa1f943f387f110361d343d28b310e1e058c11b8b3e812b006c04a85d50fca1f9c3f8881b0e9a1e940b1914f02c1058e362815b87420d6c1f440958baa1f9474d8097149618a4584407386da058c1eb815b0021012e2ab84e90036025c003800300e63bac121910907ae09241c5838f0686012c0f28b8a809701cc001810f055a13a477585a7012e02542ea87e50fce1fc43e6874d0f4a012c2c18886809701cc0cc814b09d2000c77585cb003617242d680970096125c27c858c812b01cc2748097012a079602581e50e8218b2025c04b201221b204ac01b02f6025c5228b1b163e2c3404a8a948493169c830804b05221a42121c5a70dca199c37781df0946012a0d0c30b0ba5028685185951316262405090a1080904961d386eb0782096475a8462816726548528aa6812702ec61c865314f101de13883e30562090c2b7404d97c62c9200dc561009a01dc00d88a31559006e00d804d214a26aa03bc04d00ee006c7b789ab1586165464c83bb16a901362ab807707c2171c00d8093009a16ac69887e50fce1f343a6914f024a02ca049c09300360f8c18285ab1a621f9c3a6914f2152062604b8a9c824b06ec0a582dc8127006c4d78d310fce1d3404b914f131d01de03b8093214a2b0a049c077003626aa03bc01b0b22024c03b914f0e9a1f9c698804d17de0fbc4ce407780ee16bc0c480b3200e04920c4c09717de26240afd0a51525049604b812502be429454d415f8b5e025c85482811521049616f89ae8167025c4c490a9152501de04b80770e9a1f9c2c880b317de0fbc4cf40b3812e01dc3a687e71a620132049c591003602cc2c8809700ee024c3a6879d0fce0fbc0098978816702cc204914e81670f042c88097061a326454e4093812e26448528a9e80ef453c4c88bcd153d013645183048037013400d83e30531006e00d804d24062e84026801b16ee04fc0438f6f15ea0ef42d58b55069e15a2026c01b114604fc043914f0e9a1e747b792030fce34c403b8b7c8037006c04385950752024c34290b102be0f642d4804d06d217443f3874d034a04940cc81010671013600d804d016616544f78af48167024c34285a90036013457b8ac5060e2de2049c04d0036228c043809301662de40d08ae0816742ac1dc8087016609241a78188849316bc85583b90ad102ce57b8ac5056202ca049c08701262de457082611559024e0498ba316a62b041908af081272ea404981899546114456b409392a63a4c3fc401b809a025c8ea81671d22034c43d85ad02ba05642ca801b054e0b240c48115021e134c04985d30faa1d8200dc595012e006c0c4826f16a62e445608b730e120922137c595062a2de41378b68862b165418a87ed0fca1f9c40d874d12a6349c55180a116950c565628b57172e0eec124c34f17cd06265818b2d164e2c841e386bd09ae2eda00dc5950b5a0774088810f09a60ab42e987e50fe2206c3d28161074a23b400d8b2c82c32de411b8b3c80371fe400d8b56809b0134043914f0e9a1f9c78740778ff22b643da8aa4809b228c748815902ba052c8ea85ad10f6034c0b38591012e01dc0b08249009a06244ed914e8313025c18e8a9a809b34c40c487e707820eec02642498b2209240c48b9b16462d3409a88ac83130e942c88d311e221f9c156874d1a5a043a03bc5ad0b22025c0ee80770222043c26982ad0ba606243f38ee70e9a0f041dd914f16150a664518b7684df16ac26b88250b9a2b843f2887b103632ea0b0c26f170a16bc18c8161216242dc05e8b6b07fa2b8a0b0c097062a0a641be8aaf02c22a1a1bec803203e1d2c40d886f0aae2dfa14ccb3b15560a6456f4319812e0c548ea8b6b155e407c26b90a0862b021c8ea8b1284df2e141378097062a1bac2d583190412209218ccadf0e922a1a137c097062a1bac2d58e9110f6052c1378b3b0e922a8218ac5ab010e21ec1408afe861b025c4c742998eea0a6216fc5ab13220a044c342dd8c06300a153c1671d22034c164815d02b2077408741a183420a62130cb7303a62cf20d0caad0eea2cf20c4c5ad03423b8c40d87cd031108de4a98b7c8343025c58c8b4515660b6c09a83a703a20d443c38f0a83132df44a9862f1221054e3748f750e0d03fe0aa826e812f098417581a102a608dc04b80010b56021c07f85d10fe21e943da8a6282a708dc1758097010e)) (q (ReplayFast.packedGroup 6 0x3a6c3f287590e9a16541e18561219e02545bb41d38b2a2b9c043828103a50b762a2914e83a72e1433b81d30d6628f440f87f5014d0a062928bb501762d1c7a986b90ce202f40a581590502073c5b742cf859e1bba0b7c35102dd0a9e74d8e82846f08dc0e889b482df0f240b7420184020a7e0958328836f1654270405f9dd6400c02f81b684ef173c1de87e50fe21eb43c487a50db20cac13b83e6853b28348a7429982a20a6a140c4d705010a3e2ca85ab0b9e240c3f287e702aa3a6c3a68f1715aa048c56b901f15090a062d5837884ff12f4488427d9f4a3bac13dc05f021d09be23989c284b3164c3024255a19e2c5a10cc66d1f99004e00985c70336149403885a70546072c61c80bb0bee11ec86188a10a01004e00983d30431004e0e68255141601c40e687ed0fce1fc43a687a5229e287c8bc801313a509560e68a0907820e8437585ab039a09542ca87ed003a099471d87e70f320ab4338874d081a42fc11282ef070d09563f687e51052277a10cc33d00e103fe0e989d080e3073400c815b1446073412a80ff0b2a0ec403885b102b60864164857d19c2062413d85d2843309541d89033039a0484038815b04de09640ad821884f71f943f38e9b0e9a18a413e424382420cb44fe8b2f14390866121827b02462cbc4eb40ff84aa01c40e6815b04de08648d18a2913fa03fc50e4219839a0862137d00504a909664f489f5165e285212ac15b039a28240e6812102b627b40e6815b143207340ad81890b2601c41d085b10ba61fc43d2835b18b9090e13d89dc80e3073403882428493468c4df407180e20924127c2c90bc10926038824f04b101c60e6815b00e2270a121c15b138501c60e6812102b609244f681cd02b628241218071039a056c139874d0f3a1fe486b89fc80e30734121815b143207340ad8a2913a20f04038424381a60f740cd81cd00320b1c12a82430b15095642d82c707ba034c11482a10c8219c40cd81cd0b2a00640ad83b703d6090c0df81891dc215ec5348f090dee1a74420424982b6073411b8a09039a00640ad8a23039a056c1d082550b2a16ac124873d077a06247894255815e0952135c1cd1411093e16581cd003207040e682c9049d09860e689c284b3142c12ac1cd049f093c18481cd02b616542d681891049093e0e6824982b6277a121c22903d614c211bc04f010e26e2117c9d5148108265bb88e9162d07be1ad8b36839b006c8cb85670b960a720e4c2c704520732064c67715cd031e26280c9018e1e5436785290d1a13f20b1c2c707be058c19781c90bbe197c334822300463aa20e2c3730389061e1e2818683db164417441e58752203a0f0c3bf07cd07064518332835f16ec5de41a7927e2e7a0d2c4810ca106862cc90f6831b0fb41bd41899f7a0dea0b1c0a906c905860bd85f4806b066c01a404f85d6013a090c2eb02410006175800082bf05ec12a415b82f60702024c4810091038e0bd80e2827b039446c413388c211c206dc461094100ae8cb801b8056468c00d8ac30036036c0c48129875204a206dc0db0037159c00d41298b2204d4050401b8036130a08ccb5503a20d446d690731f86402488540c58b6243b48a740ab8ae623ea050c5b104fd006e2ab802b0762006c04b837517fe1f0483c8bf70772404c79c8def184636f42b380a101560bcc17a8d611c4e2c1c7bd86e103de32bc70d820b1b9902ae09182270b2a0eac12785d10fca1f9c3c7874d063e06945828b03161604cc06240a183a2292a028c5af07820fc2015c595014200ac05e80970b5a02ac094820910b2174c0d783830fca1f9c3d6874d00a204645558479099615343c88527155d04a609e80ab014200ac05e8097162e056c26d8b670252157c5bb4129a29e1d2c151812882b7165442c83c507922d0c1738ae6827b02ac05085ad0b2a00ac05e8097162e2e141e6807510b2453c26d8b770abe2d9a055c0a10155036e00d8a32814300ac05080bd0b2a30ea050c01b1466006c2d6809714961654009828f0f45012e27281a0805700ac02580a10e4216b42ca85d30fce1d340f0909b01661ff455540a1809600ac00d80db0eca16c405087650b62165443185d30fce1d348a78561045d036e2ca80db0b5a2fcc850872a8143025c4b6898b09ae028206dc22b108502ce04b815e80eb1d2c3a6813d1df5012e0158075009600ac059876512ee1d9420a82a3130502ce00d8a33214a259a025c02b009601d655890a51339012e01585610036012c3b2897700ea10544c140758eca0efc2ca8097135626cc4c7914f026a01d43a58c4b124a036c059404b8b2a025c1918a4b0b5a012c2e941299d36049678b8ae682332f8c5b740ab8036298a015c561005502568a78b1680eb0e943fc81290f3501ce1ad8e2e809b0c94520402b809a00ac2ca801b012e298c2d885d100d31f9c3a6805180a22ab48a78a9280a32f8c2298b69026a2c3a026c02b0b2a01442d885d10fce1fc43a687a5009a453c3fc806902c22b0a034c051005616542d8804d0ba21f9c3a6914f0fe21e940348ac30e9a0e840d381a517c604945cb404d8b2a17443f3874d012e013454e40518b2a006c08c80aa80971f9c3f887a500e900ae01585950036298c2d885d10fce1d3404a80728057012c015815b077e16c424085950ad2099461d85d1049e0d3c3f380510e9a) (ReplayFast.packedGroup 6 0x2e643238ac68093005c313809500922e64151919715f22b1c1de82b1015e288c34580c583aa1e72057d197158e0a8c57c85611742453c3a5874d1d361e7478b843514f60d3c86b8b5a809302bc0248a22815f02bc57c857d027e0b9c56385ff16b6191c16d834f0cbe2fa453c823f03ca2e82057c0c5158e02bc3fa8a7b11de2e82062c3bd05622fa41a78b5b1ede185453d4095802e2df2014c9d915a628dc5704017802e00a412783d10592470480e80e3012a0cb48cb8236812b005c014824f0592407407191a3234e06a407f914f165e1d2c4fe82a716c500a607180290242092c07b8159232e41040958a3d0ea21d3c3b78785012a29e432f80c506ba03e2062c0e3012a00a4090815901ee16ac20d8522812b038c014812102b203dc820874f0f0a1d443b7824b232e28f409585a7012a1c441ae8ba912261a7421386ee812b00a4090814301c6056407b90410e963a6c1259197147a16ac291812b0b4e165400b8b8516ee1bac74184fb14c61e540698477035a12ec0e88d228053038c00b802902b2087478d80e3018a10a40ae8711077e2ea404a8b6282bb2e145bb8b43079a08820acd13b162d0316071801702d220fc51e857b02de433489d82548053158407183a905d6005c2d580290852031438883bf175202548a78b630e961d3474d879d036602f40f581ef229228f2062cb8516ee0f345978b4306da0312014c2eb01c6005c2d5887b02d2034c0b38e91147a05740ac816f03ba044408784d3055a0824388888b00522ea20b7c5ab02de1c4408c8b9e82df04645b740e381c6005c0b7812105460cb20b7c0e3002e0f7c2d585cb027e0a8c2be82e701d6061c86686330d623bf41b9857b211a3dd408986210ace0c5c13a84ef032a258208cc595089903fe4e181a714b5038e07f8595002e16ac151857d01c60624889827281ff005c09f859505d616ac15182e70afa15840e98077229e2cbc3a6891f169d01de2ca85ab16aa074c56181c31729005e00b8119009e01dc07f8123010e05bc7da823793da2cdc3818a4b0c0e2a720b7c9ed166e1c0c5258b09079615da07fc07707621f0403b91a30762046407f80e30b4e06a43bb891281ff046400b807713fa277c5148a1d09ba301c07f415794960f3c54e4017802e401403b40178232013c00b8b09002e149408c808702e6013c03b89ed02a2048c1ea908511e5005e03b811902ae005c56d91a3034e26dc59789dc802f01dc08c804f2346050c1d8815717ee142c165901302de09644e4801713ed05be03b8119069a468c16d81a702de08dc0f289be84b3038c121c5a708c9069e2ca829882af01dc08c852504a5046603b9007034e01dc80e82ad059604640438bff050e1c0c1dc8b3714960884584411986ea0bac45183a9234606c41218157044e04648a789130ea21a743b790fd03a2205a121ca3314b629d40e882db06a207920d3d22b00ed055e0b78aa680ef01dc02781a70e221654032824b15fa03dc89d9197077a184c51e4065809e019486b86bf0ce2055c19681231496072e8cb827e82af22cc2ca815713be43ac52041578b2a055c8cb804d24421cf490689d0809b22cc4e1804d08b5055e071826f10aa2862032c04f02ae1fd40e580650b2a277c56d8299024501963fa83a500ca27b45258b09153a0d5c158821280cb1fd42ca85ab0aba090c91080648487270c1aa852280cb27f439e80648397021c44581cb01c6277c4fe873d13a2224450c415784b2090c8cb81570361090e071824304dd09662ca85ab010e2ed405d86c70352453c489874d0d3a1f9c2e78f5d0dde169c07181888353165450e829916a9069e03b804f0b56282458b8ae701c641042ca8523075248848cb874b0ea21d3c3aa829909a6298c558876f0f922d0c11390d7170a1bac1e5878f034e106c5bb41a78b4e0ea409584fb034214342bc869d05e2104423b86ef035212ba03bc56100ed02562ca8711165e055489d8903219e159c0d3407780ee02543888afd0b562ea414084291e2e09643ac8b9f0e9a433c8a7913a85032ea42ca85ab010e453c3a687e70b9e136c2b38b8e830f2c9458481c3153901de04a80771ede1afc1b690650d960ffc45986710af6158416785950d3a061c14782810246244c57a428fa0ca15ec365836d0d7e465c2b381f504ea19043618346850309e4489827fa41e2a7213cd20f1585061e53a8913149501de2b080950b56165403b81b102ae07148cb81d3030e096459241878b56061c5978259169d061e5aa8b9500ca0d3c16d80cb10aa09e40c341d394ea29c414e8a4a8363290456d8123165e2bd20abc8b30b2a055c86781b11e2e1d643ad874d0e4a074c5848a9d16560554158920d04fe240a0e9d14f16aa12dc56141b1874a22cc52d8a75009a292c1a7912282af22cc2d580eb0b563c5c3ad872502ae09641478b4f157a0554158827f2419055e5618615172903ae2ca843314e101de0438bb51ea602bc35c814b05ba2bd45aa8077158503165c286eb0b2a16ac5bb84fb229e031448981350e961d3c3a6814b0d3a1e543e487e70a1a173c2698483052e169c33381570de603ac053c38b1fa5025604a8b8515ce06c453184911e2e0a5c3ac8561014e09520d8c5ab010e15842b38b77036223a204ac1d316862b9c2d58f6f14c6025478b41d38b56074c5318629012b)))) (q (q (q (ReplayFast.packedGroup 6 0x44c7401780d2005c0008019147a01b431385ab232e1fd406680e301ee1c445cf84e511d103de03480170002006451e806d0c4e1fd40719197019a16ac41988e88033033400b80690032092c2d380f7074e165409590410e9e1e1409a82bf08b60d741c0837f122a458c17e413580d2005c5c285af003203dc06684df0a450066066801700d2026485987510e9a1dbc3ce87e700321c442d782330cbe29e407181ed051100661d38b85057e07448a8801881c701a400b8b770e222ea2066c069002e02ae000892a80d3038c8d18017015601a40af812b232e2b0c0c585910e8e1d3485f406980d2005c0008595019a453c3a687e713a201b48cb813f031a173a066d1a300d22872055c0ab234604ac175806902860ec406640ab874e038c8d18069013242cc3a8874f0ede1e1415e80ab01ff04d450e40e3a3460ec4034801705d600040ac859510ce038c0af90410b4e1d3c37987c90d3a244c28789af0ae6148c2aa88e081c700044ae40cd85d608d40e890131a9901a689f80688157074411982450cbe0e1418090fc80d3038c00b80010b2a468c45180ab0292033409a914f0e961d3c3a687c90fce057437585af01fe28cc53880690c3903fe8a7874b1d36165443982b901fe2a320aed14f0e9a1f9c2ca815d009a28d40368f390b9d05768a7874b1d36165443982b9151e03fe07f861c819b005c1458af5172a1ff43a58e9b019905260a488ab14810526859874b1d360004439814906c6281a0a4c01715f903367938a748157468c1d891970b4e1bcc34e80ab1586244c2ab8ac681570ec42d386f30d3a1a4432f91a301c60334859874f0e9a1f243f38af51226052405581ec82932bac2aa8af881c7000400b88a3234605648a7874d0fce1d3c3e4874b026a165479a80e30292269c0ae861d01fe01a437581a482bb00044bb40e38002005c4518f350292038a0acc001135505261d885a70de61a7400091a31356244c2ab89ae827f16ac2d78a2481bf16ac0ba4093a136453c562406989f62fb42e7401780d200042e58017212a15f41518305016e218c27980491a1e01de04d8099157901262d5800101c625da00bc00101be02ec3388bb50d72435c1f085c70336024c02482eb187204fc32d886302920c3c00b807681bf024c024806901a700042e580df07b6034c8cb88632319034e1ed800101be0b4c1878d2a812701241d080690002024c86b899505b60d3c000922d060a16ac86b89950b2a02ec3388bb50d72260c09f89a710c609da049c00112ce16c40008049130601a478b8e9b0fca024c3fa91970f52124a049c9831e2e3a6c3cd83bd074225ac4bb83e7241a0d3c33886bf1329012603482eb01a6000409e90d707c202ec5da85c7033630e4049865b027e01240a4c3b7232205244e0413f817630e432c90d7245a0f842e385a7103a02ec61c8659176a1b1c7ae8093245a171c0cd85a7039e1bbc35182f8827b137c57380010b9604f445584f3232e2ac2069c06900022672034c0690002146403483f3038101de55388ab15b501a6069800100d20ebc30e9043055a0b148d191970b2a218c7da85ab05d606c40e9873f01fe2e52034c0d307e600041d891a32086401416882a30b2a218c2d680eb05d601a403b80ff8b56473207cc3b105a2410a071c119134d034e000896707e626bc1d891a313562cbc48989950d3a42e2034cb5b158e1c74893404d89ca29c2024c7210b2a16b403485ce80531a74489401780f23e141a78341002d00661d0835b05820f9a00bc3a12259000601480d30106034c0148049009a006400b82cb059200041d885a720261bcc37090050c5a30fc0fd40d380520ec4024804d04860062026c5570093012401480170762468c02681211662288c0af85a70c9a1bcc820869d0e9e1e148cb8ac7074e07441af8302809b00a400b83b1203a0dd44a882870596404c5638b3103a236b41a88b5a809300a400b83f3009a01241d882530546433c1018009232e1a442d486c70cbe1a243388b31012b2be48d19005012a273c5608a31244a2a9204ac2af044e0ea40e882470ed61dc43b98729050a41044fc404d80520fcc00b839f009348ac014c0490052013404a8393227502be32f864714790256014804d012a03dc1ae80af232e28f41d08711009241043a6879d086a2bf4069842905760782069c5950b8a0f74069910d037e038c5b1404d8052012400b9095113248b40008671009a048c525885503962c92026c04905520e2481988990ce248b43699095005202bc8cb85a70de61a7404a8595009a03e48a78ff317e21d2a07cc27915e902be0b28048805302bc0148255012a092a057c0290092005c84a8001162d00a601480950496465c51e866701ee0bac02485ad0b2a04ac820874b1d362e1405784291e3204948978b4307ae052c368802503be1bec1af81d1230a36e46a682d91d92050c1a5877d14f102be0248029012a092c07b859520821d2c8cb8a3d0b8a02bc1ee80d3221a06fc5a180e382960a6a057c773103616b41d38b8515ce1bac1e58677044e1c143c786b905b20b6c5a1910d02da0f6405e81e7069500a61758049212a1b4c91682a9071240cc04a80190b4e1bcc34e8595040242fc3a5874f1d361e140578f17005102be4dd88c1149d02562ab8049802e189c0248b31000218cc86781630cbe) (ReplayFast.packedGroup 6 0x24000895f0e66265a024c01b00120004036804b056a013c000861d01262324024404b8b2a0024000802b010e012c18290b700a21d940484051801200044af854912d1012e00480010b5623244af90a913a500ae000861d119245e4024401b80d216bc00d861d00da00042ca85d10fce1d3482090bf229e219c85489cc803701a42d78051000200ac1d083c1012a006c464804b0f62099204ac595009e08a41e085af00023c441569182805701a42d78051000200ac464804b12b6280c85489cd009e024e11482c5230500ae01580508123271451a835d124d021e0048001133e429455940698b2a00048e1805100d21874036859500124104049895e80d3002404d802b0096287a015c001005501462ca8001010e01a41d0835b00a101a60438595000216bc2e887e70e9a01a4000815b00da187406740698b2a000404385af0ba21f9c3a687e51036056c4a9809100d202544aa825f13e902561d8804f07a2000400d82c507f501a603480168123165400080870b5e17443f3874d02b6013c0488095031a469c16280b1023a1d8204ac001009e2ecc00d40918b2a00042d785d10fce1d3404e8016810f00040ad806d009101962328346809f01942d78091009e021c00080948157470c820409180da02444ef406580ca024604883cb00021b2204ec00104be2dba025c0010095026e00088c8812302448d18001009e02340bd808705d6050c0958d608123023402780870002024406282e480ef152c512406d80020732025c06d229d01262ca8001001201c40248a1b12be04fc025404f801200040e68077009e048c52189b70b5e02562ca90a72081013e03b8001039a013c525809b012a0f2c03b8009000208bc43781d5103d026e03b800104c1025603b8009150501de04d8095024616c4000809d0b2a01da04ec095000207344ef409b80ca025600080f300020734027808d012a025e0048b36812b3cac820409180122e12046c001039a0024514407780ea4102032c00915f90136000815b12b900260048001012e07140904009809a0004046804d054601dc03280090002012418285ab164a263c2c984e50ec6174a03bc06500122c5a026c0650002021c0e6804f149600040e6804f00ee0194091804d082a2a72026c001009a465c038404d8012000416a9197009901de0328009000207340278b1680cb01dc03280010b2a36fc1de85491192056c1518a41245a2be203bc0650002056c1518065000223240048077245a2df203bc06520821d2c74d800900ed0236151807080cb000404881cd00e2023417582a300ca288c15483892066050c07f8d6080cb00040e6800900c902460048001009a465c15182d4811b0024000826a809b172c0264077824a298a036c74d197901a63fe8b3a8093000443a401790ee266a004c01700120b2428540198002025c8528a9c802f000400c8009205a005c00084e6802f0024000902d003500260008009010e048c00b81cd00e2013c10185c313da292c0008b310b2a037200bc0010092005c0b040498b9600240438049009b00040b5401982c2169c8ca86e517ed005e8cb80f880130bac1d883f30012228c1298519011900261f9800100122324820874b1d360062004d1a307e60ec40008017039a01c410191970012169c34885a90d8e465432f86890d3a19c404a89131439005e9158016809300048cb801b002d006633f8a7a802f000406084068003005c00c800100921c4447e913b219e18cc2ca83a5173e197c8634049802e012402680190852021c1ee8b1704aa43343588633049615ec2bf837300d2221401a8229065e3e54171833501ea3e6c0e3825d012101a60268019002e09545b78b17015e18ca00cc0170032433c31990cd0d6204842bd81c506e6054c3608069010e02ec5a3811301ae03543108139117d01a6000804d003204842ab83050b560714867804901d5006602480170002172c00c8a4b010e0a8c2be84df00ed012600b85b1009201b4034871122764334867858f05d901a600b806d0092013458b85cb00d243342c7809d04aa2dbc04d800105f60dcc31986b1076a16c427981191a1e28f46e0825d110a098c111831280db012402680aa80d3013400b82551065012603484df009101a600085cb00da012403482fb038a01de05b807722d102763ab812280d3005c0368069164a0efc20c804880d3013400b804900da06ac09e8b0f0afa2a4c04e8068809301b4026800100320bec0e2855700920c12036d0cf03560134151801901a604f2034c0010b9608d452a404d80d201b4867804d113a09ba026c06906de01b406688a300d2433c1158001016e01342e5856709ee343a066c06d00d2000444e896680db01a431990cf0002033417d80df0e620dc403683ad07a20fdc156865f01c6026c323864b1599038e5cf8abd079a0aca06fc00100d2033417d801702460dbc866858f219e18c420140cd800201a417d90cf134e16c41b782fb0ace25dc0db89a280db17ec034c01700d201b48cb80df019a057c45189ec81bf005c036800100d21464525406d8032137c0368069019a228c00b8703166e2a7428289ec819b005c5254069802e00640349197045a005c2ca8757205a048a034c01900da01a43a58e9b002e456459b406d8032005c1f984df153a037c5984069802e42cc54e4019802e)) (q (ReplayFast.packedGroup 6 0x276311829280fb13ac0568f99022201f402f4079900e01e4223843919cd01e666f84411cf500b682784210d0600b203bc57f1f59017e2cf89091fce161482840498aa22df200bc02916de01245cf8017075a02cc5cc805f14e20dc43e083f9169e0f4444b8aee802f01dc00b808700f200a45b7814b1da229c40a7902a80f300640248b9f00522dbc00b808700be29c41d4912f0eb21d3487c85a480bf00a45b780770b821f4404e819309e1012603b802920622dba014c0b3009229c41df80288093017c5cf83c100532e6400b80870092004c03b903b003200a455e8099057e027a014c077207600643fa904d00522e5202fcb99074a005c0438049002601dc0bb8bb5169e1ae41ab815122d62e542ce805f003201e415f86811579017e1d28017010e01dc0bb8b4f06ae2e640a8916b07e9012603b902700be2e7c00b808700ee43ec3a58e9b0f9a02cc5cc8f3114e2158c7a98049170d02ce2a8807680bf005c043807700be29c42a885590ac62e645ca8c5f170d017e03b864300be005c0438b4f06ae2bbc37c83e300ee038433b8deb016340ec1bb405f80ee190c57786f907b242dc07086771732158c5c3805f0856381204fc3a509b1005e2b280768027004c00b896701661494146899d016226ac2cc809f13660f0427d903b0aca00644ae845b0f961a748269176813f004c00b896701661494146899d0b820f8438587670d72006486b8565132a25741ab8151013d02ce05989ae813f027c2b581d6802f02fc00b895c817f02fc09580c1133a0d740598831135d030605989af017e468c009903113660ec44d5824d0f82265205fc0192076004a059c551002502c62ac8012815f159404340ab9ea62d1c1f086430b82066c2d081f121163cfc2758bb518721c3429f86532186228453c9074814303c4444409d87a62fd42e087bb020a1f4204bc5c10fa1006e00d8097013740ec00c4097803615944e88097003628cc1d485510ab22b1c561814f165e45ac553835d200a2ac204bc097003611a4558835d08d216842e0812b05d605ec6a986e70dca11946ad8fb107120ddc83381bb1a9a0cdc0ff8d4e812f0bac0bd81430ab2006a024c14b009102561ae812f1061024e6bf8da702fe39da048c5f3191a060c6a0408d9dc207da03ac14f02a2296a038cbfd177205f46004069897e381200cc01900d2292c0368469162d01b600c806d0aca27b2036c071165600642d08069149617040bd855102861774598812d21f6158c27d874f163a11543e4841303422c9434e8f99232e1bcc377898f153a0e2425380990856017c67e406980da263c03a8b1720a601d43ac874d162e0064034808d13d901b603a8b17077e00e44f6806d166200645df87590e9a023687d902280eb06ac00c8075131e023454e809101060ab41648ad102ae02d43388f0d166d02460498091166d024e6a28018812300642a886df06d62cc401286bd1611023600c8075131e017616583af09810006000805c810f00041bd407780022e7203ac001166a01d48188b3680eb000459a807513da156c5958077010e2b4203bc077166201d44f68c53017e1d643ae875b0e9a1de43c58bcd153a0ebc4a88b0903d20adc0aa86bd0505021e5958599079a40b454e9087213501de0008b3500ea154c4f6407580022cd41e68c3d0eb21d3403a812d204501d682f8b25232e2a741d5884680e300042ac8b3480db00042a88b3480d300042b28b3480a335c46be843b1af1013e1d28f8721f501362d081f480970f7c7fe40498b6613ec62c40398002159402e402b8b3e38a200ec4a51fdd006e0008aca8033000459a4017800215944d84013800226c2004c001136200e4000c00100da0482000c04f0012005c1278013009e0004004807103922a7400d8b17078216bc15d8264802f004c525801d003616bc00b8595000200240388013009e072454e83ab00ea43e438140178026007452580010026152458b40098012004c000806d012e16bc00b90a9065a45e454e40178026263a004c04f001200740af801701261654000801b0b5e17443f3874d002600644b68eff1319005e00e802b0b2a000400d85af0ba21f9c3a6801680571654000801b0b5e17443f3874d0026115a00bc00902be004c0008017232e02ca00ec06d002627b200dc0970027165400e85af000217443f3874d229e41043f283a90dd600ac009801b039a013c02482c900960f1c16d8e3b0f1e19c4112840d0491012e8d189f68093165400e85af000217443f3874d229e41043f887a50fca206c00981cd0092254c3fc8a030a962812024c001039a27f2015c0490b6200042ca83a9025202842e88131024e00ac3f24049802616c400081cd001216541d481290142174409587e513fe287c74d862900ed004e000801b003a16bc2ca83a90ba21f943f3874d229e42fc09881270056410400081cd009e270c0098bc3144500ae40d8e9b0dd60f34503912f20fa1c0406180c6803b00042ca80ab0119006e00d91a3009200ac2d78001009616542e887e70e9a410411d85950b5e00042e887e70e9a42fc3b090410fe21e943cc83a90dd6253c4ab83c1003a445c1778239070d012e024802b003600048bc815b009a097c50c40498ac2006a015c01b2346006c024806d0b2a0024000802b010e2004025892713a61ccc554404b8b2a) (ReplayFast.packedGroup 6 0x26c8028af913be2bd457e8019049a2b6a072c5590ac6413a071c20d0ebe04ea06fc05d19190376037900e8053112401440d989c600a206bc4d500510356223802881a7111401440d1888600a2067c4410051033621f8028819710f401440c9887600a2062c439005102fe225802881433fbc05040bb8a821a5a05bc767001102761ab8178812713442ba84cc80fb0b6c1a9814d025e467c106406b8ac60022030c5590bb617647f5405d80d600a2028c59f00110136000805109da02ec03080010aca0edc026805100021bcc05d84ed00ba147c88e8f7880bb0edc819800120760edc026800100a213ac05d86f30dc2021c05f84ed013a040c02e8029003e02dc04981eb00f9024e05b800100a213ac04380bf009a0edc37984ed0176027402e8029003e031406c807d8aa205cc049807d0192355421d8d5681930a7c0bf8d8507ca3652049c09300fa375c6ad83e5053d0316070807d018a0294063c35d003103160178d5c80fb01f401440bf809a0edc02880010dea19942ec84eb0176007c084880d020620540dc83d90322154402a8bd90461027601e809c80ab015486d881902e102ee05d80b700020144275804d003e0edc2ec86f50de6197c3328023011e163428b8f1d0a6e140408f81990122021a05dc551000102de02683b708c9023e24f847f011e043a02ec05d000101fe003800f00fd00ae0158028816708bc0a7882e80a30edc0268465000240ec3fa8565232e021c2a8904d110a1b8400f80c500a23b5c2b18fa518cd01460bd814300a2158c0144051805e0142058ca63029e2df204ecd3d013a108a057c5a1001102b601488b11bf9028e2158028805700ac84c8cd108823992038c367026e0c5a037c06f005101b623a80710051013e2098029805200242348009006a026c03683b12346050c3e08551009d026e81d800880db00d4509402996ce00242ac8009211e00a45c4800902ee2d241d281a300d900a60148b8e80db15945094029801200a48cb806d012b1564004406d80da0f040048b89156e16642b2903b1426116c58e406d801201b42758029001101b600480350aa240ec04b8a1317162c745358559014500e62a88008806b15940044029815e156404d8029171215445358095171500a62348b67207615940a18215171200a432180ab01c220ac6ae40298052165c2b28087207601b41ae846900722e3c1e0845b156e1a848268ecd006900e62b280870b4205dc3408857169200e405b835719f5028e04a8b88801b10b42f885ef1dd600340078686812317cc24a8090813f0d6457f4051813e0142032c0e900c9027e04f8d7b087235ca04fc43f088a35ba01cc039058502662a98008810b190c004405b9ea6016c5a3407d85ee21ac341400980020022034c5590841013e0b9821514a23502026c5a1000100e611a809912e100be09580188057399c737843d19a9007e000801f0ce200ac05d801f015a0b1c16582ad014a0d840178559009e2202017c3bd07822bf2015c01f015a0b1c165802b014a08bc48683610ac61544415882f00de053c7828bbe8057007c33884b10d8e013200fc02b003e134c845401f80fa0b1c00f8df91be6288408684ed1f02327c6fa8c0f042e087c1058daf1bc2028c6e1401f8056422c275801700d213ac276802b01a20b1c5108f73021a3e0401c80ad02160414042801f005e085c10f820b013e34145ea8d071a16028e1288257066240e204fc4ed090e29ac0d78aea805f0b1c5108f81020a042c0868c7718f600bc247809f194d007e224887117723e8431f91810cb2007a042cf81194a344469a80a3010a21c2051cf81005e123c70a809f84b630cc42e40859f421d4c29e8547223a02fa034c02b0b7e0b1c706810d0216041427584ed01a232a468a8d3700d2112470b86db0e0d01a6017848f1c3a096c6dc81fd042e37245ee8e16805f2ba40658a66805701f401785850056005c03482c701c2021470684890916387412e8d14810b1764017402b89d600aa034c2c701c201f46fc40618aa23e92017c2c701c201f46fc8c1b00d202146f5802f1c1a0434030402f9bd6306c1638235005e018665482071b9241a4030833b067e3bcc1ce862c805f0394017408580d201f416380e11bf200e4165823501ca0214706809f005f041c080802e813f0b1c07082cb007201f403480851bf2383465484470ab2025c0518d5d0ac615440584085869a0384086810509da0214217809f014615642a88d5d01630c6c10a40a391060c6c1b38547119d021640a83d9016101a603e82c701c237e405682351b2201a46f587d1016604147d3406981ca0604654810d020e0404706802f9a2a34dc017848b010a028c39a87ab0c1e385c7e0806881670b1c0708d9100fa37e405680390fa204342768ca90dce02cc70b84490ab215440a1836714a1030e22e8fa4814b03245c2407d8ac6156403e803d08423d2c75e407d818e030c163855900fa10847f780a4818f13ac2ed85590265030e7cc8559018603162b1841e8187179402640ad8072021c2758219007202b47cc808681831cec7a089e4815b0b1c01c80c1010e13ac05685590ac63c940528424818300e404384eb0072021c3358fcd0c463af203cc38904d901c603c88071136336a031c06300e102fe6c7817d1ab502ce6c8817d1ab9027e43686e723f1))) (q (q (ReplayFast.packedGroup 6 0x25457a4069807e02a40568073027603ac777801f00d200f409f4069827603ac03480a8815b008c09d80eb003e056404c8021883e10842f485e7000e140401040a9812e00fc07580ad00b3008c0758058812f03ac09d8097011e00fc00b80a9004603ac00f803904f902a6011815701d603d409b8103015202e6686848f1be102a606481491a5d01fe6ab80c91aa901060ab8e09019237f201fc03f0c6e05ac31d801f0082040c152815f0276005c0758095007200d4039807f00aa05740464041807e18ec31c815f027603ac00f8097012a1b9c02080e50f5d00860a580ab000a000c23f80210b19025e2f28095083d00fe075803e8037090400d408d81fa2b9c57e8a4115f230b457a408b807202c2020c0950dce3be4082810f1bc6476406580f2807f04ec04b864f004f185c0b44023829602ac0758023011617bc01380390859009e011813b003e0424046802701d603d437086ee8047010401180eb007e02544808536807f00d40848041004601cc04a86e7012200fc715404180461624013810901d603d429a842d1dd617c400780950a01008e2c680230cbe007c2c68023017202a40208c09180a08fc00d40b9812a046400f858d071e0e6c0cf813b0172099c0ce8035028206240f186e7071e0e642274119803e16341c7839b033e04ec05c8267033a009c30d81d90c4a04647fb8035031303ac2c68027021204ec03180f4823305649094027827603ac00f87df1fde3bbc02184ab0bce0464045814b0a2a16341c7839b004e099c72741859b1a06146c54187809e294a0c2c0c51b1105ee6b980bf1905018e031808682ef05dc6be41799926323c0698c9482ef35e40648d7082eb007c7d18295022903965bb804f002d0026072800880ab0154004406180c200220b8c4ad001105be825800880d301a4004405f80be002203bc0770011012e025800882db3ddc004416b896200220b4cfb10011059e62780088017002c00441659e8e00220b1ced1001105868db800882bf0bfc004415d9f4e00220adc1bd0011052e2ec80088233167400440f98b82002205ec5dd001102ae2ed8008814b035c00b4097811e3dfa049c0c923b1023e0268714811b195404740858012422c004859f0c6a0232024c0ab012a002407c8009009200245c285b9010a02945bb852509f604641ec88b9102a052c05e806b014614bc3e98727012e134c04941598ab60022055c0ab0011055e70a8d11091e37d2060c8650011027e04f80c082ab18fc02ccedf003e016413d4117803e00f408b4121818a324206cc0d90025031e09080c6822f010c08b4153a23a3dc20a4c4c71bf2032470b413f80de325c6528211193504f66c58d8f01923622087ce73021e39b2083c01f0105041608383e50209041e083813d23b2032c64d413d9ca2476c730409f86c2027a09cce51198a0344729400182721b84000413b89d6002209cc45901d604de6fb8e150192380a09ac01f022d036606c801681ff31e40658d1a80fb01f472c40c781fe3a0204ecfb1000213d203ecccb0196397a000cfb1000100ce64f80cf1be1007e04a8039018e01f404d801f077e2e8409182ad0b32116c00c401f813601f401c80c7024600cc00f8009055a29d45188a490b32027422d8a5702ee1b8a03ec0c700fa00e45be4133993e034c652413199120334642412f9ab2356c05f8c7c825704bc09580d501a6335a097ce6719aa00a473a412b99a202fc73441299b4a03546d040c78136031a093c009024e17942b188eb0849049e2b1842c81bb1b9c25c40c7812a049c06380090246037403e829f0ac604a427d814f0b6e3a0c3ac875b0f8e150c39281850a5e032c2cc850c825301f45bb4127818e1494004812301ba053c0bd803300fa049c0948177012a05cc0a1829f0556351a094c0c700fa2e12093c0c700fa2e14091817b00fa00240bb809e818f037409182ad074a031c10940dd81360372092c0cb1b450376019807d14c600cc04a8a750032048c1ae83a50012158c06e412381f20022090c121018a033c671412199d2035473e4105995e37f40658e0881f31594039403381f2002400f811d020a3e9c0de80390065047604b800882332d0c0528b7716fa06d45c240338b82066c2d090330dea1bcc38a86a700661a8a089cdfd1c26031470441119fde21fc08b4101820204446fa80c51c01044606980cd1be1043e0658cd8821b378c6f080c91bcd042e78e86e881df020407741079cba39840658cce820337fc6f980c91c1503fe67680cb1d0903e67cc800880e7026c00c808701f201cc03e83b10b4e465c30440f9941200240438073232e0b5c7cc82ad0ab2270c0ed8a1c80e70024043809b232e199c0ef807314120064043919713a2074415d8daa80e7383c04180870cce026c8cb81df1412006403989d081ef017465140f38dce327204fc0c11e82027a045c08b01e503d607a8c9f194a032465040f581ea37d40658e0081eb03440148df081e7126c23f40f18a8e0022075c4ed001103a6001842481c73e9448c8114816b37ac65481811b2101f600491b70d3a40142a8809b08d240c42ac80e9003e0ab400d80190aca1b5c11380b500fa2e8453a8ba90d7a146a05acb5b13fa2d8c52d814f01c501f61d380b5150601f451440b581d602d453d40eb8d7a0092074c009059215442b285592062) (ReplayFast.packedGroup 6 0x2ac0a5840b084a10842f484970089001600480ab029600b40358039012a00141ec81bb0016012424b8084801702ac0a5806b012a3be430c84970b1a23fc29b40058012052c000806b007200d404a8005002a3332002c03500d60024000814b0016025400e8291004214e400d8039007a00fc002800311ca233201fc009015601ac01c8035012a109434184210dd2125c07688a11ea6016c0c7403d9d3e05740ad8165072201e44728c2912d60b3404f8138801700f40294009806a00e401f804301f20024005801591ca06e40dd83dd1125002e04a8035007201ac016803f0016010c07c804f0012008429c801b084a1a0c8278421062e00540238ddb0f4e01e416980ef0025011e03d809f00bd005602885e901f21274254881d0a6e14041ee80150371002e07c8539008e148438c8425209e17a40058fe90951002e0288f8f001638cc0a14043807e03e4027806b0085013e0358095009e3be2021c0f907b2008c0dd403f801200fc021803d083a039c009403f80d6025401f400980d6002201fd04f0d0605a2016c02d006a123403580950a7200e40cd8173071e0e641888c0117fa301441c8c0c805b0e3c0cd806b012a00e401a803f081600b201fc38f072a0e641a286d702dd008601c8095024d006e0358039012a008401f8093020e0174034801b00d601b403e4093804200e403590e280db0084083805d00d2006c01a803900e601ac04a816101361b84095817f030201b46cd808d9906034c644406d828a3baa010c10700ba006c010808d00d901be0378d9f024a324a037c06f019e03546ce4021804202363708160804301ac04a8539020e0174034801b006a01cc010852102863cb41d682e0810700bc0134069806a01ac0348083003e0202034c035003601ac01c8095010601a400f8143011e014405e80f9200a05ca00dc3b1003600e401a83f90f820f4c0b9407780020302034c039006a22742818172803700d4039806b012a01a400083d107f202041d6801a80d301a436b816080d3058c0008035007201cc035816700d2038405a80b301be004a034c00100bb01ac01a8080804b028c02e8ca080430094010405f80d2017c73780bf1ce1017e06880cf1ce900960128d9b02fa060c0678d98804b00840348d9b02fe32540668c90804700e40124021804600846bd80cf1af9009601a809500fe01dc1078539004a023422f868300a2017a047c08701b243ca012c07f0a7a083c3fd802500e502361b38316810b163435180bb0dd100860118021017e35e203bc039011a01dc042408d80fe02540288421006a2392042c08500fe025401a88e50965021603f809500863fbc21285e90a6e00e404684a901f20212046c19b010b00d40b9407f8a7a0402013c02702ed01f60bc8129005202fc6cf406f8242323a034ccd519a6033466b405f8816016607c80bc809b000400f804d00f900ce01980c501aa328202bc46b009f014405e404d809a031406a8cc8809b331c0678e56808302ac0a58fe5008e147424b80db0b1a17a4020811f01321402025c6e101390126055814b0842107c00285e90bce051c8084041808e38aa01fceeb085a179407440379dd610b4007897e804f009c06680d31add009e6bd80c51ae50096037802f004704c464340178046000400f803901c6025408981010dce005c0528001003e37cc6ea8de507ca039200bc001003e00e4071802302021b6c01286e702260144042816d002e38346ea8de50df646c2011c0010013025400f80090221005e000801f0072038c01a8073012a005c0528b7700922df40588009030a028c096840b0236355a00bc001003e00e407180d7002e009c004811302021b9c8ec4009800201440b6801f0072038c04a811700121094011805e804f000400f8411018a044c08091db0dce378a011c00100ee009c0118170804f0004013803701f600fc04a8fef020100fe000809500ee3b1c00f86190dce05c41a480350072020c043801702ba3f64152808c804f009c000806d0047188c0b4402181a20334643401b8286024200cc07f1ab5000609d80eb00020064408809c80030064010802301d6007c000863517ae09a400d40018042006400f80eb004604ec00b803f009e012c000804d0082055c04980b8809b008400f80eb004604ec00b803f0032013c0258001032e055c05c80c91ba208146e188e3042236ba025c04b0dce03d2025c105021e1ab48ec848f01fd0066010813b011e3b847ae83df009a02dc00c80eb009602bc0fc838d100a3dd401f801f0a7600d4039835d01ea04340818f91054100fe09d801702be11e40248a630b76008433880eb09a600fc027803916fa028c26487bd012a005c5bb80e50b2e13ec62d8790809f008c0758154807f013c09d80eb1dde057c011801f01e20284148803e809f04ec0758eef02be03ac5be80a30046007c13e8d0d1ba636c411e804d156100fe1208ab0804300e4075803f0276008c00f8095004100fe00f80eb007e025c02c80f50206013c13881f301f9013e04b8059007e03ac07a815f027603ac0278057012a039202bc103012e016443e404f8206025c02c887d009e040c07580c9007e052469a404f809e007c08182a500ae025c02c8069007e03ac8ed8de3032e405c6e98e01042236c2027c09700b200fc09d801701d603d4081887d009e)) (q (ReplayFast.packedGroup 5 0x3bac001842d0bca109401b86e7093200742c640079dd6000c006819f033a018c88e80108003000404a806b000a1b9c02e80f50dca0a440b4400580d600e401a8095000a002400b8001001e0074009847b002a03d40a98019003600c440980070076015410d8071005e01ca00dc095006a01ac00b8001001e001400a80f502a6006a00ac03900d600d404a80c30a7a3bac88e8014803b305c60780c9005230440618bb88027003c0048017029601440358039012a16340108013006e006e007800500d600d40868019005a01ca009c01702960024028858d001e00e404a801c801f005c007803900d6438c00d8001060a00d403980250025005e01a80730012014401c801f006a005c02c8172802f005c015863b00d600140048f7f00ad00ae00b86db0dc2002401583430716446a015c0170dc200241c4911a803f007c007c06b006a003a00fc03900d6005c8718005001600ac037818102fe366c64280c51905005e0358005002e00d403f8073008201f200bc00500d600e40618100801300140358039006a021c0048033002e00fc055801f0186010609581810266328a01fc00900d600e42898033002e01ac01c80090fe600d40438095007e066c07c800c807f0d1c01ec07516b6053453d403380d614f4004401f80d600e400487ef1f4600d404a80ab223a05d404740178072005c03590e30011005e004800500d600e404a801700fa052c0558c0100190076030811f20ea042a00bc0090072030a004c06b00ee0024002818500661b6c03b8009006a021c002801b00d600e404a803d002e0104182801f0086019c00e834700160e9401f804502fe35dc1f28d62808b3914807832716a500760358005003600e41828043006a0254471884901ba19341b0801c808700ac06383e50099010636d80050016010200bc01b00d600e402180170609010e01a808700d602540a78151008601140c38a74808b01dc08e404380661b6c3708009014e05ba020c03f0a5639940bf8d6e807f39ac0bf8d74807b01dc08e8035010e006c045403380ee00140358100805b05fc09e400980ee0022010c0ab029600e404a8084801300d40358009001f003c040401d9ad6359c0628d68801f006c0358016801300d4043800500d6002400f8135022a022401990f2801700d404a809b0285002601a808700d6036407b8012800b00b40358039006a0254004829100820014005801d0096003a00ec08710fe0242007c0090156052c0168039012a125c2c6800f000e140483a86930dd1003e004802d029602ac24b858d012a00d401c806b000a002c0208001084a17a4280800f00f6005604880728017) (q (ReplayFast.packedGroup 2 0xe002800b0136048c00086e700d600e400180070186020a003c007005e0232003c06701aa00bc0bd40038246000408e8003000a002c04d80af00021b7c373806b007200bc0138d4b0fe6019401e400380020014373806b0045000600280010dca05a2000c095006a00e4035814b0156000400280c3000e) (ReplayFast.packedGroup 0 0x80050dca1b9c03580950246026c0b4800b000600bc30f8f25025d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29336 : (runProg 6 (evenMask 217) (s29336,get4 s29336 0) p29336).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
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
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  intro h14 h16 h20 h39 h56 h80 h103 h108 h120 h124 h126 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s29336 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3814,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z994 20),Z5003,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6234 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2520 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z192 u84 84),Z4231,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1167,Z5306,Z1167,Z1167⟩,⟨Z1924,Z6753,Z1924,Z1924⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7747 u128 128),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z385,Z4526,Z385,Z385⟩,⟨Z1332,Z5589,Z1332,Z1332⟩,⟨Z2133,(R Z6916 u128 128),Z2133,Z2133⟩,Z3234⟩,⟨⟨Z573,Z4817,Z573,Z573⟩,⟨(R u29 Z1474 29),(R (R Z5743 u56 56) u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2317 109),(R (R Z7293 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3563⟩⟩,⟨⟨⟨Z35,Z3883,Z35,Z35⟩,⟨(R u20 Z1010 20),Z5042,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1760,(R (R (R Z6346 u16 16) u80 80) u128 128),Z1760,Z1760⟩,⟨(R u113 Z2555 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u14 Z267 14),Z4334,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1195,Z5443,Z1195,Z1195⟩,⟨Z1961,(R (R Z6784 u16 16) u80 80),Z1961,Z1961⟩,(R Z2970 u60 60)⟩,⟨⟨(R u65 Z446 65),(R (R Z4608 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1368,Z5618,Z1368,Z1368⟩,⟨Z2182,(R Z7015 u128 128),Z2182,Z2182⟩,Z3327⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4859,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z5839 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z7356,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4056,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1111,(R (R Z5231 u56 56) u120 120),Z1111,Z1111⟩,⟨Z1825,Z6434,Z1825,Z1825⟩,⟨(R u113 Z2614 113),Z7572,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u39 Z309 39),Z4396,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u20 Z1218 20),Z5488,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u39 Z1987 39),Z6812,(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u124 Z3026 124)⟩,⟨⟨(R Z507 u78 78),(R (R Z4694 u56 56) u120 120),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1407,Z5658,Z1407,Z1407⟩,⟨Z2231,(R (R Z7173 u16 16) u80 80),Z2231,Z2231⟩,Z3417⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4932,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1557 29),Z5986,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2412 109),(R (R Z7412 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4099,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1139,Z5263,Z1139,Z1139⟩,⟨(R u108 Z1855 108),Z6550,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2757 u56 56),(R Z7659 u128 128),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4455 u56 56) u120 120),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u93 Z1286 93),Z5535,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2041,Z6844,Z2041,Z2041⟩,(R u124 (R u108 Z3092 108) 124)⟩,⟨⟨Z545,Z4769,Z545,Z545⟩,⟨(R u20 Z1430 20),Z5701,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u124 (R u108 Z2284 108) 124),(R (R (R Z7201 u16 16) u80 80) u128 128),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,Z3467⟩,⟨⟨(R Z932 u84 84),Z4978,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1595 93),Z6066,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2494 49),(R (R Z7434 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z998 20),(R (R Z5008 u56 56) u120 120),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6302 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2527 49),(R (R (R Z7460 u16 16) u80 80) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4239 u56 56) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1174,Z5422,Z1174,Z1174⟩,⟨Z1936,Z6758,Z1936,Z1936⟩,⟨Z2893,Z7813,Z2893,Z2893⟩⟩,⟨⟨Z392,(R (R Z4540 u56 56) u120 120),Z392,Z392⟩,⟨Z1342,(R (R Z5594 u56 56) u120 120),Z1342,Z1342⟩,⟨Z2156,(R (R Z6934 u16 16) u80 80),Z2156,Z2156⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4827,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u93 Z1484 93),(R (R Z5770 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2324 109),(R (R Z7297 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3976,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1070 93),(R (R Z5053 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1765,Z6358,Z1765,Z1765⟩,⟨Z2574,Z7490,Z2574,Z2574⟩⟩,⟨⟨Z285,Z4344,Z285,Z285⟩,⟨Z1199,Z5453,Z1199,Z1199⟩,⟨Z1968,(R (R Z6789 u16 16) u80 80),Z1968,Z1968⟩,(R u124 Z2976 124)⟩,⟨⟨(R u14 Z466 14),Z4654,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1381,Z5633,Z1381,Z1381⟩,⟨Z2205,(R (R Z7069 u16 16) u80 80),Z2205,Z2205⟩,Z3337⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4875,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5849 u56 56) u120 120),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2382,(R (R Z7398 u16 16) u80 80),Z2382,Z2382⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4068,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1118,Z5241,Z1118,Z1118⟩,⟨Z1834,Z6470,Z1834,Z1834⟩,⟨(R u20 Z2644 20),Z7582,(R u20 Z2644 20),(R u20 Z2644 20)⟩⟩,⟨⟨(R u39 Z318 39),Z4422,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1235,Z5498,Z1235,Z1235⟩,⟨(R u39 Z1998 39),Z6820,(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R u124 Z3031 124)⟩,⟨⟨(R Z511 u78 78),(R (R Z4719 u56 56) u120 120),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1411,(R (R Z5668 u56 56) u120 120),Z1411,Z1411⟩,⟨(R u108 Z2270 108),Z7179,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3434⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4954,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1567 29),Z6006,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2433 u103 103),(R (R Z7419 u16 16) u80 80),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3710⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4108 u56 56) u120 120),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1144,Z5271,Z1144,Z1144⟩,⟨(R u108 Z1859 108),(R Z6599 u128 128),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u126 Z2778 126),Z7691,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z356,Z4475,Z356,Z356⟩,⟨Z1304,Z5542,Z1304,Z1304⟩,⟨Z2069,(R Z6855 u128 128),Z2069,Z2069⟩,(R (R u124 Z3100 124) u128 128)⟩,⟨⟨Z555,Z4783,Z555,Z555⟩,⟨Z1445,Z5718,Z1445,Z1445⟩,⟨(R u108 Z2290 108),Z7239,(R u108 Z2290 108),(R u108 Z2290 108)⟩,Z3512⟩,⟨⟨(R u20 Z941 20),Z4982,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1629 u16 16),Z6086,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2508 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z1002 20),Z5016,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1712,(R (R Z6314 u16 16) u80 80),Z1712,Z1712⟩,⟨(R u49 Z2531 49),(R (R Z7466 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z244,Z4314,Z244,Z244⟩,⟨Z1179,Z5431,Z1179,Z1179⟩,⟨Z1945,Z6770,Z1945,Z1945⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z401 u80 80),Z4564,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1354,Z5601,Z1354,Z1354⟩,⟨Z2161,(R (R Z6940 u16 16) u80 80),Z2161,Z2161⟩,Z3274⟩,⟨⟨(R u108 Z600 108),Z4837,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u93 Z1489 93),Z5796,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2330 45),(R (R Z7303 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4010,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1083 93),Z5216,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1814 u103 103),Z6382,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2579 49),(R Z7511 u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4355 u56 56) u120 120),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1203,(R (R Z5460 u56 56) u120 120),Z1203,Z1203⟩,⟨Z1973,Z6793,Z1973,Z1973⟩,(R u126 (R u124 Z2985 124) 126)⟩,⟨⟨(R u14 Z476 14),Z4670,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1388,(R (R Z5639 u56 56) u120 120),Z1388,Z1388⟩,⟨(R Z2212 u44 44),(R (R Z7073 u16 16) u80 80),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3352⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4894 u56 56) u120 120),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5875,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u45 Z2386 45),(R (R Z7402 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3652⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4075,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1122,Z5248,Z1122,Z1122⟩,⟨(R u108 Z1846 108),Z6498,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2682 49),Z7634,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z332,Z4434,Z332,Z332⟩,⟨(R (R Z1250 u84 84) u120 120),(R (R Z5517 u56 56) u120 120),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R u39 Z2002 39),Z6829,(R u39 Z2002 39),(R u39 Z2002 39)⟩,(R u124 Z3035 124)⟩,⟨⟨Z522,Z4737,Z522,Z522⟩,⟨(R u20 Z1415 20),Z5679,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u124 (R u108 Z2274 108) 124),(R (R Z7190 u16 16) u80 80),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,Z3455⟩,⟨⟨(R u20 Z894 20),(R (R Z4962 u56 56) u120 120),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1581 93),Z6034,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2458 u16 16) u44 44),(R (R Z7424 u16 16) u80 80),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3719⟩⟩,⟨⟨⟨Z163,Z4196,Z163,Z163⟩,⟨Z1148,(R (R Z5281 u56 56) u120 120),Z1148,Z1148⟩,⟨Z1863,Z6654,Z1863,Z1863⟩,⟨Z2787,Z7699,Z2787,Z2787⟩⟩,⟨⟨Z366,Z4491,Z366,Z366⟩,⟨Z1316,Z5566,Z1316,Z1316⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R Z6886 u16 16) u80 80),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩,⟨⟨Z560,Z4803,Z560,Z560⟩,⟨(R u124 Z1452 124),Z5724,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2300 45),Z7249,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3533⟩,⟨⟨(R Z984 u84 84),Z4991,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1637,Z6118,Z1637,Z1637⟩,⟨(R u113 Z2512 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3875,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z1006 20),(R (R Z5025 u56 56) u120 120),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1736,(R (R Z6330 u16 16) u80 80),Z1736,Z1736⟩,⟨(R u113 Z2551 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u14 Z261 14),Z4320,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1187,Z5436,Z1187,Z1187⟩,⟨Z1953,(R (R Z6780 u16 16) u80 80),Z1953,Z1953⟩,(R u113 Z2934 113)⟩,⟨⟨(R u1 Z408 1),Z4588,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1358,Z5607,Z1358,Z1358⟩,⟨(R u108 Z2174 108),(R (R (R Z6945 u16 16) u80 80) u128 128),(R u108 Z2174 108),(R u108 Z2174 108)⟩,Z3320⟩,⟨⟨(R Z612 u80 80),Z4850,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1494 93),(R (R Z5803 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z7344,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4028,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1098,Z5223,Z1098,Z1098⟩,⟨Z1819,Z6406,Z1819,Z1819⟩,⟨(R u113 Z2604 113),(R Z7556 u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z298 u78 78),Z4374,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1209,Z5475,Z1209,Z1209⟩,⟨(R u39 Z1978 39),Z6806,(R u39 Z1978 39),(R u39 Z1978 39)⟩,Z2999⟩,⟨⟨Z488,(R (R Z4678 u56 56) u120 120),Z488,Z488⟩,⟨Z1395,Z5653,Z1395,Z1395⟩,⟨(R u108 Z2220 108),(R (R Z7080 u16 16) u80 80),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3393⟩,⟨⟨(R Z772 u80 80),Z4924,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1553,(R (R Z5970 u16 16) u80 80),Z1553,Z1553⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z7407 u16 16) u80 80),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4083,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1133,Z5253,Z1133,Z1133⟩,⟨Z1851,Z6534,Z1851,Z1851⟩,⟨(R u113 Z2719 113),Z7644,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z347,Z4448,Z347,Z347⟩,⟨Z1254,Z5526,Z1254,Z1254⟩,⟨(R u39 Z2034 39),(R Z6838 u128 128),(R u39 Z2034 39),(R u39 Z2034 39)⟩,(R u124 Z3082 124)⟩,⟨⟨Z539,Z4742,Z539,Z539⟩,⟨(R u20 Z1421 20),Z5693,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u124 (R u108 Z2280 108) 124),(R (R Z7194 u16 16) u80 80),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,Z3462⟩,⟨⟨Z927,Z4968,Z927,Z927⟩,⟨(R u93 Z1591 93),Z6050,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u108 Z2466 108),(R (R Z7429 u16 16) u80 80),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3733⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4208,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1155,Z5298,Z1155,Z1155⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6720,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2828,Z7733,Z2828,Z2828⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4500 u56 56) u120 120),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1327,(R (R Z5573 u56 56) u120 120),Z1327,Z1327⟩,⟨Z2083,Z6905,Z2083,Z2083⟩,Z3211⟩,⟨⟨Z564,Z4812,Z564,Z564⟩,⟨(R u29 Z1468 29),Z5737,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z7257,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3540⟩,⟨⟨(R u20 Z990 20),Z4996,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R (R Z1655 u80 80) u128 128),Z6146,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2516 113),(R (R Z7449 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3816,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z995 20),Z5005,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6238,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2521 113),(R (R Z7456 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z193 u84 84),Z4232,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1169,(R (R Z5309 u56 56) u120 120),Z1169,Z1169⟩,⟨Z1925,Z6754,Z1925,Z1925⟩,⟨(R (R Z2837 u103 103) u120 120),Z7770,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z386,Z4528,Z386,Z386⟩,⟨Z1333,Z5591,Z1333,Z1333⟩,⟨Z2136,(R (R Z6917 u16 16) u80 80),Z2136,Z2136⟩,Z3235⟩,⟨⟨Z579,(R (R Z4822 u56 56) u120 120),Z579,Z579⟩,⟨(R u29 Z1476 29),Z5746,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2318 109),(R (R Z7294 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3884,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z1011 20),(R (R Z5043 u56 56) u120 120),(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨Z1761,(R (R (R Z6347 u16 16) u80 80) u128 128),Z1761,Z1761⟩,⟨(R u113 Z2556 113),(R (R (R Z7485 u16 16) u80 80) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z270,Z4336,Z270,Z270⟩,⟨Z1196,Z5447,Z1196,Z1196⟩,⟨Z1962,(R (R Z6785 u16 16) u80 80),Z1962,Z1962⟩,(R Z2971 u62 62)⟩,⟨⟨(R u65 Z447 65),Z4618,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1370,Z5619,Z1370,Z1370⟩,⟨Z2187,Z7039,Z2187,Z2187⟩,Z3328⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R Z4864 u56 56) u120 120),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1502 29),Z5842,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2360 109),Z7362,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4062,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1114,Z5234,Z1114,Z1114⟩,⟨Z1828,Z6450,Z1828,Z1828⟩,⟨(R u113 Z2615 113),(R Z7577 u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z4406 u56 56) u120 120),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R Z1225 u56 56),(R (R Z5490 u56 56) u120 120),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R u39 Z1989 39),(R Z6817 u128 128),(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R u124 Z3028 124)⟩,⟨⟨(R Z508 u78 78),(R (R Z4695 u56 56) u120 120),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1408,(R (R Z5659 u56 56) u120 120),Z1408,Z1408⟩,⟨Z2235,Z7175,Z2235,Z2235⟩,Z3427⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4933 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1564 29),Z5990,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2420 109),(R (R Z7413 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4100,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1140,(R (R Z5264 u56 56) u120 120),Z1140,Z1140⟩,⟨Z1856,Z6554,Z1856,Z1856⟩,⟨(R u126 Z2768 126),(R Z7677 u128 128),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4456 u56 56) u120 120),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1287 93),Z5536,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2043,(R Z6847 u128 128),Z2043,Z2043⟩,(R u124 Z3093 124)⟩,⟨⟨Z546,Z4773,Z546,Z546⟩,⟨Z1440,(R (R Z5704 u56 56) u120 120),Z1440,Z1440⟩,⟨(R u124 (R u108 Z2285 108) 124),Z7228,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,Z3493⟩,⟨⟨(R Z933 u84 84),Z4979,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1606,Z6070,Z1606,Z1606⟩,⟨(R u49 Z2505 49),(R (R Z7435 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3847,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z999 20),Z5011,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6303 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2528 49),(R (R Z7462 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4240 u56 56) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1175,Z5425,Z1175,Z1175⟩,⟨Z1937,Z6761,Z1937,Z1937⟩,(R u49 Z2895 49)⟩,⟨⟨Z395,Z4551,Z395,Z395⟩,⟨Z1344,Z5597,Z1344,Z1344⟩,⟨(R Z2157 u44 44),(R (R Z6935 u16 16) u80 80),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4829,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u93 Z1485 93),(R (R Z5775 u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2326 109),(R (R Z7298 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3984,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1076 93),Z5209,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 Z1770 39),Z6362,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2576 49),Z7495,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z286,Z4350,Z286,Z286⟩,⟨Z1200,Z5455,Z1200,Z1200⟩,⟨Z1969,(R (R Z6790 u16 16) u80 80),Z1969,Z1969⟩,(R u126 Z2979 126)⟩,⟨⟨(R u14 Z471 14),(R (R Z4658 u56 56) u120 120),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1382,(R (R Z5634 u56 56) u120 120),Z1382,Z1382⟩,⟨Z2209,(R (R Z7070 u16 16) u80 80),Z2209,Z2209⟩,Z3339⟩,⟨⟨Z724,(R (R Z4885 u56 56) u120 120),Z724,Z724⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z5853 u56 56) u120 120),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2383 45),(R (R Z7399 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3635⟩⟩,⟨⟨⟨Z87,Z4070,Z87,Z87⟩,⟨Z1119,(R (R Z5243 u56 56) u120 120),Z1119,Z1119⟩,⟨Z1837,Z6474,Z1837,Z1837⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z7622 u128 128),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u39 Z320 39),Z4424,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1241,(R (R Z5499 u56 56) u120 120),Z1241,Z1241⟩,⟨(R u39 Z1999 39),Z6821,(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R u124 Z3032 124)⟩,⟨⟨Z512,(R (R Z4720 u56 56) u120 120),Z512,Z512⟩,⟨Z1412,Z5673,Z1412,Z1412⟩,⟨(R u124 (R u108 Z2271 108) 124),Z7180,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,Z3451⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4957,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1568 29),Z6010,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2435,(R (R Z7421 u16 16) u80 80),Z2435,Z2435⟩,Z3715⟩⟩,⟨⟨⟨Z159,Z4119,Z159,Z159⟩,⟨Z1145,(R (R Z5273 u56 56) u120 120),Z1145,Z1145⟩,⟨Z1860,Z6606,Z1860,Z1860⟩,⟨Z2779,Z7695,Z2779,Z2779⟩⟩,⟨⟨Z357,Z4478,Z357,Z357⟩,⟨Z1307,(R (R Z5547 u56 56) u120 120),Z1307,Z1307⟩,⟨Z2071,Z6857,Z2071,Z2071⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z556,Z4799,Z556,Z556⟩,⟨(R u124 Z1446 124),Z5719,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2297 45),Z7240,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3527⟩,⟨⟨Z979,Z4985,Z979,Z979⟩,⟨(R Z1630 u16 16),Z6090,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2509 113),(R (R Z7440 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3861,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z1003 20),(R (R Z5017 u56 56) u120 120),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1723,(R (R Z6318 u16 16) u80 80),Z1723,Z1723⟩,⟨(R u49 Z2532 49),(R (R (R Z7467 u16 16) u80 80) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z247,Z4316,Z247,Z247⟩,⟨Z1180,Z5432,Z1180,Z1180⟩,⟨Z1946,Z6771,Z1946,Z1946⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z403 u80 80),Z4566,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1355,Z5602,Z1355,Z1355⟩,⟨(R Z2162 u44 44),(R (R Z6941 u16 16) u80 80),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3317⟩,⟨⟨(R u108 Z601 108),Z4838,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u93 Z1490 93),Z5797,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2331 45),(R (R Z7305 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4012,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1091,(R (R Z5218 u56 56) u120 120),Z1091,Z1091⟩,⟨Z1815,Z6386,Z1815,Z1815⟩,⟨(R u49 Z2587 49),Z7516,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4356 u56 56) u120 120),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1204,Z5463,Z1204,Z1204⟩,⟨Z1974,Z6795,Z1974,Z1974⟩,(R u124 Z2987 124)⟩,⟨⟨(R u14 Z477 14),Z4671,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1389,Z5642,Z1389,Z1389⟩,⟨Z2215,(R (R Z7074 u16 16) u80 80),Z2215,Z2215⟩,Z3372⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z4900 u56 56) u120 120),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1531 93),Z5919,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z7403 u16 16) u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4076,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1125,Z5249,Z1125,Z1125⟩,⟨Z1847,Z6502,Z1847,Z1847⟩,⟨(R u113 Z2708 113),Z7637,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z334,Z4442,Z334,Z334⟩,⟨(R Z1251 u120 120),Z5521,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2030,Z6830,Z2030,Z2030⟩,Z3044⟩,⟨⟨Z525,Z4738,Z525,Z525⟩,⟨Z1416,Z5687,Z1416,Z1416⟩,⟨(R u108 Z2275 108),(R (R Z7191 u16 16) u80 80),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3456⟩,⟨⟨(R u20 Z898 20),Z4965,(R u20 Z898 20),(R u20 Z898 20)⟩,⟨(R u93 Z1582 93),Z6035,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2459 u16 16),(R (R Z7425 u16 16) u80 80),(R Z2459 u16 16),(R Z2459 u16 16)⟩,Z3721⟩⟩,⟨⟨⟨Z178,Z4202,Z178,Z178⟩,⟨Z1149,Z5293,Z1149,Z1149⟩,⟨(R u108 Z1864 108),Z6658,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2802,(R Z7704 u128 128),Z2802,Z2802⟩⟩,⟨⟨Z369,Z4492,Z369,Z369⟩,⟨Z1321,Z5567,Z1321,Z1321⟩,⟨(R (R Z2080 u103 103) u120 120),Z6887,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩,⟨⟨Z561,Z4804,Z561,Z561⟩,⟨(R u124 Z1455 124),Z5732,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2302 45),Z7251,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3536⟩,⟨⟨(R Z985 u84 84),Z4992,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1643,Z6122,Z1643,Z1643⟩,⟨(R u113 Z2513 113),(R (R Z7445 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3880,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z1007 20),Z5028,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1737,(R (R Z6334 u16 16) u80 80),Z1737,Z1737⟩,⟨(R u113 Z2552 113),(R (R (R Z7478 u16 16) u80 80) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u14 Z262 14),Z4322,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1190,Z5437,Z1190,Z1190⟩,⟨Z1954,(R (R Z6781 u16 16) u80 80),Z1954,Z1954⟩,(R Z2942 u125 125)⟩,⟨⟨(R u65 Z434 65),Z4594,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1359,Z5610,Z1359,Z1359⟩,⟨(R u108 Z2176 108),Z6983,(R u108 Z2176 108),(R u108 Z2176 108)⟩,Z3323⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4852,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1496 93),Z5806,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z7345,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4034 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1101,Z5224,Z1101,Z1101⟩,⟨Z1821,Z6410,Z1821,Z1821⟩,⟨(R u113 Z2605 113),Z7567,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z299 u78 78),Z4376,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u20 Z1212 20),Z5476,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u39 Z1981 39),Z6807,(R u39 Z1981 39),(R u39 Z1981 39)⟩,Z3011⟩,⟨⟨Z499,(R (R Z4679 u56 56) u120 120),Z499,Z499⟩,⟨Z1400,Z5654,Z1400,Z1400⟩,⟨(R u108 Z2223 108),(R (R (R Z7081 u16 16) u80 80) u128 128),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3395⟩,⟨⟨(R Z773 u80 80),Z4926,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1554 29),Z5974,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z7409 u16 16) u80 80),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4084,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1134,(R (R Z5254 u56 56) u120 120),Z1134,Z1134⟩,⟨(R u108 Z1852 108),Z6535,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2720 113),Z7648,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z348 u103 103),Z4450,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u29 Z1255 29),(R (R Z5528 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z2035 39),Z6839,(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R u124 (R u108 Z3086 108) 124)⟩,⟨⟨Z541,Z4744,Z541,Z541⟩,⟨(R u20 Z1424 20),(R (R Z5694 u56 56) u120 120),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u108 Z2281 108),(R (R Z7196 u16 16) u80 80),(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3463⟩,⟨⟨Z928,Z4970,Z928,Z928⟩,⟨(R u93 Z1592 93),Z6054,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u108 Z2472 108),(R (R Z7430 u16 16) u80 80),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3735⟩⟩,⟨⟨⟨Z189,Z4216,Z189,Z189⟩,⟨Z1158,(R (R Z5299 u56 56) u120 120),Z1158,Z1158⟩,⟨(R u109 Z1905 109),(R (R Z6733 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2831,Z7735,Z2831,Z2831⟩⟩,⟨⟨Z380,Z4510,Z380,Z380⟩,⟨Z1328,(R (R Z5577 u56 56) u120 120),Z1328,Z1328⟩,⟨(R u45 Z2084 45),Z6906,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3216⟩,⟨⟨Z565,Z4813,Z565,Z565⟩,⟨(R u29 Z1470 29),Z5738,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2313 109),Z7259,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3542⟩,⟨⟨(R u20 Z991 20),Z4997,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R (R Z1656 u80 80) u128 128),Z6154,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2517 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3817,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z996 20),Z5006,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6294 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),(R (R Z7457 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4236,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1170,Z5419,Z1170,Z1170⟩,⟨Z1928,Z6755,Z1928,Z1928⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z7775 u128 128),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z389,(R (R Z4538 u56 56) u120 120),Z389,Z389⟩,⟨Z1335,Z5592,Z1335,Z1335⟩,⟨Z2144,(R (R Z6932 u16 16) u80 80),Z2144,Z2144⟩,Z3237⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4825,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u29 Z1477 29),(R (R Z5749 u56 56) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2319 109),(R (R Z7295 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3885,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1042,Z5046,Z1042,Z1042⟩,⟨Z1762,Z6350,Z1762,Z1762⟩,⟨(R u113 Z2557 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z276,Z4341,Z276,Z276⟩,⟨Z1197,Z5448,Z1197,Z1197⟩,⟨Z1963,(R (R Z6787 u16 16) u80 80),Z1963,Z1963⟩,(R (R Z2972 u60 60) u62 62)⟩,⟨⟨Z459,Z4650,Z459,Z459⟩,⟨Z1376,(R (R Z5621 u56 56) u120 120),Z1376,Z1376⟩,⟨Z2189,(R (R Z7053 u16 16) u80 80),Z2189,Z2189⟩,Z3333⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4869,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z5843 u56 56) u120 120),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z7371,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4065,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1116,Z5237,Z1116,Z1116⟩,⟨Z1830,Z6454,Z1830,Z1830⟩,⟨(R u113 Z2616 113),Z7578,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z314,(R (R Z4408 u56 56) u120 120),Z314,Z314⟩,⟨Z1229,Z5493,Z1229,Z1229⟩,⟨(R u39 Z1993 39),Z6818,(R u39 Z1993 39),(R u39 Z1993 39)⟩,(R u124 Z3029 124)⟩,⟨⟨Z509,(R (R Z4696 u56 56) u120 120),Z509,Z509⟩,⟨Z1409,Z5662,Z1409,Z1409⟩,⟨Z2241,Z7176,Z2241,Z2241⟩,Z3432⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4936,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1565 29),Z5994,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2421 109),(R (R Z7415 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4106 u56 56) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1142,Z5267,Z1142,Z1142⟩,⟨Z1857,(R Z6567 u128 128),Z1857,Z1857⟩,⟨(R u126 Z2769 126),Z7688,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z353,Z4466,Z353,Z353⟩,⟨(R u93 Z1292 93),Z5537,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2045,Z6848,Z2045,Z2045⟩,(R u124 (R u108 Z3094 108) 124)⟩,⟨⟨Z550,Z4775,Z550,Z550⟩,⟨Z1442,Z5710,Z1442,Z1442⟩,⟨(R u124 (R u108 Z2287 108) 124),Z7234,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,Z3495⟩,⟨⟨Z934,Z4980,Z934,Z934⟩,⟨Z1624,Z6078,Z1624,Z1624⟩,⟨(R u113 Z2506 113),(R (R Z7436 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3848,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z1000 20),Z5012,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6306 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2529 49),(R (R Z7464 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4251,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1177,(R (R Z5427 u56 56) u120 120),Z1177,Z1177⟩,⟨Z1940,(R (R Z6764 u16 16) u80 80),Z1940,Z1940⟩,(R u49 Z2907 49)⟩,⟨⟨Z398,Z4556,Z398,Z398⟩,⟨Z1347,Z5598,Z1347,Z1347⟩,⟨(R Z2158 u44 44),(R (R Z6937 u16 16) u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u108 Z595 108),Z4831,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u93 Z1486 93),(R (R Z5779 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z7299 u16 16) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3998,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1077 93),Z5213,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1812 u103 103),Z6366,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2577 49),(R Z7500 u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z289,Z4352,Z289,Z289⟩,⟨Z1201,Z5457,Z1201,Z1201⟩,⟨Z1971,(R (R Z6791 u16 16) u80 80),Z1971,Z1971⟩,(R u126 (R u124 Z2983 124) 126)⟩,⟨⟨(R u14 Z472 14),(R (R Z4659 u56 56) u120 120),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1383,Z5637,Z1383,Z1383⟩,⟨(R Z2210 u44 44),(R (R Z7071 u16 16) u80 80),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3341⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4888,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1527 93),(R (R Z5859 u56 56) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z7400 u16 16) u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4071,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1120,Z5246,Z1120,Z1120⟩,⟨(R Z1840 u44 44),Z6478,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u124 Z2668 124),(R Z7629 u128 128),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z328,Z4430,Z328,Z328⟩,⟨(R Z1248 u84 84),(R (R Z5505 u56 56) u120 120),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u39 Z2000 39),Z6823,(R u39 Z2000 39),(R u39 Z2000 39)⟩,(R u124 Z3033 124)⟩,⟨⟨Z518,Z4734,Z518,Z518⟩,⟨Z1413,Z5674,Z1413,Z1413⟩,⟨(R u108 Z2272 108),(R (R Z7188 u16 16) u80 80),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3452⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4959,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1569 29),Z6014,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2456 u44 44),(R (R (R Z7422 u16 16) u80 80) u128 128),(R Z2456 u44 44),(R Z2456 u44 44)⟩,Z3716⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4120,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1146,Z5278,Z1146,Z1146⟩,⟨(R u108 Z1861 108),Z6610,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u126 Z2780 126),(R Z7696 u128 128),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z360,Z4486,Z360,Z360⟩,⟨Z1309,Z5552,Z1309,Z1309⟩,⟨Z2074,(R Z6862 u128 128),Z2074,Z2074⟩,(R u126 Z3201 126)⟩,⟨⟨Z557,Z4800,Z557,Z557⟩,⟨(R u124 Z1449 124),Z5720,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2298 45),(R Z7247 u128 128),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3528⟩,⟨⟨Z980,(R (R Z4987 u56 56) u120 120),Z980,Z980⟩,⟨(R Z1631 u16 16),(R (R Z6110 u16 16) u80 80),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2510 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3866,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z1004 20),Z5022,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1734,(R (R Z6319 u16 16) u80 80),Z1734,Z1734⟩,⟨(R u113 Z2549 113),(R (R Z7474 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u14 Z255 14),Z4317,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1181,Z5433,Z1181,Z1181⟩,⟨Z1948,Z6773,Z1948,Z1948⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z404 u80 80),Z4568,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1356,Z5603,Z1356,Z1356⟩,⟨(R u108 Z2164 108),(R (R Z6942 u16 16) u80 80),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3318⟩,⟨⟨(R u108 Z606 108),(R (R Z4845 u56 56) u120 120),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u93 Z1491 93),(R (R Z5798 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R (R Z7306 u16 16) u80 80) u128 128),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4022,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1095,Z5221,Z1095,Z1095⟩,⟨(R Z1817 u103 103),Z6394,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2602 113),Z7518,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z296,Z4366,Z296,Z296⟩,⟨(R u20 Z1206 20),Z5464,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1975,Z6800,Z1975,Z1975⟩,(R u126 Z2990 126)⟩,⟨⟨(R u14 Z478 14),Z4672,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1391,(R (R Z5643 u56 56) u120 120),Z1391,Z1391⟩,⟨(R u108 Z2217 108),(R (R Z7076 u16 16) u80 80),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3375⟩,⟨⟨(R Z750 u13 13),Z4922,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5954,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u45 Z2394 45),(R (R Z7405 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4080,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1128,Z5251,Z1128,Z1128⟩,⟨(R u108 Z1849 108),Z6510,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2713 113),(R Z7642 u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z340,Z4444,Z340,Z340⟩,⟨(R (R Z1252 u84 84) u120 120),Z5523,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R u39 Z2031 39),Z6831,(R u39 Z2031 39),(R u39 Z2031 39)⟩,Z3051⟩,⟨⟨Z531,Z4739,Z531,Z531⟩,⟨(R u20 Z1418 20),(R (R Z5689 u56 56) u120 120),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u124 (R u108 Z2276 108) 124),(R (R Z7192 u16 16) u80 80),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,Z3458⟩,⟨⟨Z908,Z4966,Z908,Z908⟩,⟨(R u93 Z1583 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2460 u16 16) u44 44),(R (R Z7426 u16 16) u80 80),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,Z3722⟩⟩,⟨⟨⟨Z180,Z4203,Z180,Z180⟩,⟨Z1152,(R (R Z5294 u56 56) u120 120),Z1152,Z1152⟩,⟨Z1867,Z6674,Z1867,Z1867⟩,⟨Z2805,Z7706,Z2805,Z2805⟩⟩,⟨⟨Z372,(R (R Z4498 u56 56) u120 120),Z372,Z372⟩,⟨Z1322,(R (R Z5568 u56 56) u120 120),Z1322,Z1322⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z6902 u16 16) u80 80),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩,⟨⟨Z562,Z4806,Z562,Z562⟩,⟨(R u124 Z1458 124),Z5733,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2303 45),Z7255,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3538⟩,⟨⟨(R Z986 u84 84),Z4993,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1653 u80 80),Z6126,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2514 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z1008 20),(R (R Z5038 u56 56) u120 120),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1750,(R (R Z6338 u16 16) u80 80),Z1750,Z1750⟩,⟨(R u113 Z2553 113),(R (R Z7479 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z263,Z4326,Z263,Z263⟩,⟨Z1192,(R (R Z5439 u56 56) u120 120),Z1192,Z1192⟩,⟨Z1957,(R (R Z6782 u16 16) u80 80),Z1957,Z1957⟩,Z2946⟩,⟨⟨(R u65 Z440 65),(R (R Z4606 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1360,(R (R Z5613 u56 56) u120 120),Z1360,Z1360⟩,⟨(R u108 Z2177 108),(R Z6991 u128 128),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3325⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4855 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5807 u56 56) u120 120),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2356 109),Z7353,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4035 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1107,Z5229,Z1107,Z1107⟩,⟨Z1822,Z6426,Z1822,Z1822⟩,⟨(R u113 Z2612 113),Z7568,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z300,Z4386,Z300,Z300⟩,⟨(R u20 Z1213 20),(R (R Z5477 u56 56) u120 120),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u39 Z1983 39),Z6808,(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z3018⟩,⟨⟨Z501,(R (R Z4680 u56 56) u120 120),Z501,Z501⟩,⟨Z1402,Z5656,Z1402,Z1402⟩,⟨(R u108 Z2224 108),Z7091,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3399⟩,⟨⟨(R Z774 u80 80),Z4928,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1555 29),Z5978,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2398 45),(R (R (R Z7410 u16 16) u80 80) u128 128),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4094,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1137,Z5257,Z1137,Z1137⟩,⟨(R u108 Z1853 108),Z6538,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2731 u125 125),(R Z7651 u128 128),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R Z349 u103 103),Z4452,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1278,Z5531,Z1278,Z1278⟩,⟨(R u39 Z2037 39),Z6840,(R u39 Z2037 39),(R u39 Z2037 39)⟩,(R u124 Z3087 124)⟩,⟨⟨Z543,(R (R Z4747 u56 56) u120 120),Z543,Z543⟩,⟨Z1425,Z5697,Z1425,Z1425⟩,⟨(R u124 (R u108 Z2282 108) 124),(R (R Z7198 u16 16) u80 80),(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,Z3464⟩,⟨⟨(R Z930 u84 84),Z4972,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1593 93),Z6058,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R Z7432 u16 16) u80 80),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,Z3737⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4226,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1161,Z5302,Z1161,Z1161⟩,⟨(R u109 Z1906 109),(R (R Z6749 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z7740 u128 128),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z382,Z4511,Z382,Z382⟩,⟨Z1330,(R (R Z5583 u56 56) u120 120),Z1330,Z1330⟩,⟨Z2107,Z6908,Z2107,Z2107⟩,Z3217⟩,⟨⟨Z567,Z4814,Z567,Z567⟩,⟨(R u29 Z1472 29),(R (R Z5739 u56 56) u120 120),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2314 109),Z7266,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3551⟩,⟨⟨(R u20 Z992 20),(R (R Z4998 u56 56) u120 120),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R Z6174 u16 16) u80 80),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2518 113),(R (R (R Z7452 u16 16) u80 80) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z997 20),Z5007,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6298 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2525 49),(R (R Z7459 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4238 u56 56) u120 120),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1172,Z5420,Z1172,Z1172⟩,⟨Z1931,Z6756,Z1931,Z1931⟩,⟨(R Z2839 u103 103),Z7812,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z391,(R (R Z4539 u56 56) u120 120),Z391,Z391⟩,⟨Z1341,Z5593,Z1341,Z1341⟩,⟨Z2145,(R (R Z6933 u16 16) u80 80),Z2145,Z2145⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4826,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z5757 u56 56) u120 120),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2321 109),(R (R Z7296 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3886,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1044 29),(R (R Z5047 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1763,Z6354,Z1763,Z1763⟩,⟨(R u113 Z2558 113),(R (R (R Z7487 u16 16) u80 80) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z277,Z4342,Z277,Z277⟩,⟨Z1198,(R (R Z5450 u56 56) u120 120),Z1198,Z1198⟩,⟨Z1966,(R (R Z6788 u16 16) u80 80),Z1966,Z1966⟩,(R u126 (R u124 Z2973 124) 126)⟩,⟨⟨(R u14 Z465 14),Z4652,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1380,Z5632,Z1380,Z1380⟩,⟨Z2204,(R (R Z7068 u16 16) u80 80),Z2204,Z2204⟩,Z3335⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z4872 u56 56) u120 120),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 Z1505 29),Z5846,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z7387 u128 128),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4066,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1117,Z5238,Z1117,Z1117⟩,⟨Z1831,Z6462,Z1831,Z1831⟩,⟨(R u113 Z2617 113),Z7580,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u39 Z315 39),Z4418,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1230,(R (R Z5495 u56 56) u120 120),Z1230,Z1230⟩,⟨(R u39 Z1996 39),Z6819,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u124 Z3030 124)⟩,⟨⟨(R Z510 u78 78),(R (R Z4718 u56 56) u120 120),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1410,Z5666,Z1410,Z1410⟩,⟨(R u108 Z2269 108),Z7177,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3433⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4953,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1566 29),Z5998,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2424 109),(R (R Z7417 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3708⟩⟩,⟨⟨⟨Z141,(R (R Z4107 u56 56) u120 120),Z141,Z141⟩,⟨Z1143,Z5268,Z1143,Z1143⟩,⟨(R u108 Z1858 108),Z6578,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u126 Z2777 126),Z7689,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z354,Z4472,Z354,Z354⟩,⟨(R u93 Z1293 93),(R (R Z5538 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2048,Z6850,Z2048,Z2048⟩,(R u124 (R u108 Z3098 108) 124)⟩,⟨⟨Z551,(R (R Z4780 u56 56) u120 120),Z551,Z551⟩,⟨(R u124 Z1443 124),(R (R Z5713 u56 56) u120 120),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u124 (R u108 Z2288 108) 124),Z7238,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,Z3496⟩,⟨⟨Z936,Z4981,Z936,Z936⟩,⟨(R Z1627 u16 16),Z6082,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2507 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3850,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z1001 20),Z5014,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6310 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2530 49),(R (R Z7465 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4252,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1178,Z5430,Z1178,Z1178⟩,⟨Z1943,Z6769,Z1943,Z1943⟩,(R u49 Z2908 49)⟩,⟨⟨(R Z400 u80 80),Z4562,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1348,Z5599,Z1348,Z1348⟩,⟨(R Z2159 u44 44),(R (R Z6938 u16 16) u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R Z3263 u125 125)⟩,⟨⟨Z599,(R (R Z4834 u56 56) u120 120),Z599,Z599⟩,⟨(R u93 Z1487 93),(R (R Z5785 u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2329,(R (R Z7301 u16 16) u80 80),Z2329,Z2329⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4008,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1082 93),Z5215,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1813 u103 103),Z6378,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2578 49),Z7501,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z292,(R (R Z4354 u56 56) u120 120),Z292,Z292⟩,⟨(R u20 Z1202 20),Z5458,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1972,(R (R (R Z6792 u16 16) u80 80) u128 128),Z1972,Z1972⟩,(R u126 (R u124 Z2984 124) 126)⟩,⟨⟨Z475,(R (R Z4660 u56 56) u120 120),Z475,Z475⟩,⟨Z1386,Z5638,Z1386,Z1386⟩,⟨(R Z2211 u44 44),(R (R Z7072 u16 16) u80 80),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3351⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z4890 u56 56) u120 120),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1528 93),(R (R Z5865 u56 56) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2385 45),(R (R Z7401 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4072,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1121,Z5247,Z1121,Z1121⟩,⟨Z1845,Z6494,Z1845,Z1845⟩,⟨(R (R Z2677 u84 84) u120 120),Z7633,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z329,Z4431,Z329,Z329⟩,⟨(R (R Z1249 u84 84) u120 120),Z5515,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u39 Z2001 39),(R Z6828 u128 128),(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u124 Z3034 124)⟩,⟨⟨Z519,Z4736,Z519,Z519⟩,⟨Z1414,(R (R Z5676 u56 56) u120 120),Z1414,Z1414⟩,⟨(R u108 Z2273 108),(R (R Z7189 u16 16) u80 80),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3454⟩,⟨⟨Z883,Z4960,Z883,Z883⟩,⟨(R u93 Z1580 93),Z6030,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z7423 u16 16) u80 80),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3718⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4194,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1147,Z5279,Z1147,Z1147⟩,⟨(R u108 Z1862 108),Z6615,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2783 u120 120),Z7697,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z365,Z4488,Z365,Z365⟩,⟨Z1310,(R (R Z5555 u56 56) u120 120),Z1310,Z1310⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6873 u128 128),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩,⟨⟨Z559,Z4802,Z559,Z559⟩,⟨Z1451,(R (R Z5721 u56 56) u120 120),Z1451,Z1451⟩,⟨(R u45 Z2299 45),Z7248,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3531⟩,⟨⟨(R Z983 u84 84),Z4990,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1632 u16 16),Z6114,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u113 Z2511 113),(R (R (R Z7443 u16 16) u80 80) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3868,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z1005 20),Z5023,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1735,(R (R Z6326 u16 16) u80 80),Z1735,Z1735⟩,⟨(R u113 Z2550 113),(R (R Z7475 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u14 Z256 14),Z4318,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1184,Z5434,Z1184,Z1184⟩,⟨Z1951,(R (R Z6779 u16 16) u80 80),Z1951,Z1951⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z405 u80 80),(R (R Z4576 u56 56) u120 120),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1357,(R (R Z5604 u56 56) u120 120),Z1357,Z1357⟩,⟨(R u108 Z2165 108),(R (R Z6944 u16 16) u80 80),(R u108 Z2165 108),(R u108 Z2165 108)⟩,Z3319⟩,⟨⟨(R u108 Z611 108),Z4848,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u93 Z1493 93),Z5801,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2334 45),Z7321,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4024,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1096,Z5222,Z1096,Z1096⟩,⟨Z1818,Z6402,Z1818,Z1818⟩,⟨(R u113 Z2603 113),Z7527,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z297 u78 78),Z4370,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u20 Z1207 20),(R (R Z5469 u56 56) u120 120),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1976,(R Z6805 u128 128),Z1976,Z1976⟩,(R u126 Z2991 126)⟩,⟨⟨Z483,(R (R Z4677 u56 56) u120 120),Z483,Z483⟩,⟨Z1394,(R (R Z5649 u56 56) u120 120),Z1394,Z1394⟩,⟨(R u108 Z2219 108),(R (R Z7078 u16 16) u80 80),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3378⟩,⟨⟨(R Z771 u80 80),Z4923,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5958,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u45 Z2395 45),(R (R Z7406 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4082,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1132,Z5252,Z1132,Z1132⟩,⟨Z1850,Z6518,Z1850,Z1850⟩,⟨(R u113 Z2714 113),Z7643,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z343,Z4447,Z343,Z343⟩,⟨(R (R Z1253 u84 84) u120 120),Z5525,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u39 Z2032 39),Z6833,(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u124 (R u108 Z3081 108) 124)⟩,⟨⟨Z536,Z4740,Z536,Z536⟩,⟨Z1419,Z5692,Z1419,Z1419⟩,⟨(R u124 (R u108 Z2278 108) 124),(R (R Z7193 u16 16) u80 80),(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,Z3460⟩,⟨⟨Z926,Z4967,Z926,Z926⟩,⟨(R u93 Z1590 93),Z6046,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2461 u16 16) u44 44),(R (R Z7428 u16 16) u80 80),(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,Z3724⟩⟩,⟨⟨⟨Z185,Z4207,Z185,Z185⟩,⟨Z1154,Z5297,Z1154,Z1154⟩,⟨Z1871,(R (R Z6716 u16 16) u80 80),Z1871,Z1871⟩,⟨(R u39 Z2807 39),(R Z7722 u128 128),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4499 u56 56) u120 120),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1323,Z5571,Z1323,Z1323⟩,⟨(R Z2082 u120 120),Z6903,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨Z563,(R (R Z4809 u56 56) u120 120),Z563,Z563⟩,⟨(R Z1460 u84 84),(R (R Z5734 u56 56) u120 120),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u45 Z2306 45),(R Z7256 u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3539⟩,⟨⟨Z988,Z4995,Z988,Z988⟩,⟨(R Z1654 u128 128),Z6130,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2515 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3882,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z1009 20),Z5041,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1759,(R (R Z6342 u16 16) u80 80),Z1759,Z1759⟩,⟨(R u113 Z2554 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u14 Z265 14),Z4333,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1193,Z5442,Z1193,Z1193⟩,⟨Z1960,(R (R Z6783 u16 16) u80 80),Z1960,Z1960⟩,(R (R Z2969 u60 60) u62 62)⟩,⟨⟨(R u65 Z441 65),(R (R Z4607 u56 56) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1363,Z5616,Z1363,Z1363⟩,⟨(R u108 Z2178 108),Z7011,(R u108 Z2178 108),(R u108 Z2178 108)⟩,Z3326⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4858,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1500,(R (R Z5813 u56 56) u120 120),Z1500,Z1500⟩,⟨(R u109 Z2357 109),Z7354,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4036 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1108,Z5230,Z1108,Z1108⟩,⟨Z1824,Z6430,Z1824,Z1824⟩,⟨(R u113 Z2613 113),Z7570,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z308,Z4394,Z308,Z308⟩,⟨Z1215,Z5480,Z1215,Z1215⟩,⟨(R u39 Z1984 39),Z6810,(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R Z3021 u60 60)⟩,⟨⟨(R Z506 u78 78),Z4692,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1403,Z5657,Z1403,Z1403⟩,⟨(R u108 Z2225 108),Z7137,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3415⟩,⟨⟨Z776,Z4930,Z776,Z776⟩,⟨(R u29 Z1556 29),Z5982,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2411 109),(R (R Z7411 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4096,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1138,Z5262,Z1138,Z1138⟩,⟨Z1854,Z6546,Z1854,Z1854⟩,⟨Z2734,Z7652,Z2734,Z2734⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4454 u56 56) u120 120),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u93 Z1281 93),Z5533,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z2039 39),Z6842,(R u39 Z2039 39),(R u39 Z2039 39)⟩,(R u124 (R u108 Z3088 108) 124)⟩,⟨⟨Z544,Z4750,Z544,Z544⟩,⟨(R u20 Z1427 20),(R (R Z5698 u56 56) u120 120),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u108 Z2283 108),(R (R Z7200 u16 16) u80 80),(R u108 Z2283 108),(R u108 Z2283 108)⟩,Z3465⟩,⟨⟨(R Z931 u84 84),(R (R Z4975 u56 56) u120 120),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1594 93),Z6062,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2492 49),(R (R (R Z7433 u16 16) u80 80) u128 128),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3739⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4228,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1164,(R (R Z5303 u56 56) u120 120),Z1164,Z1164⟩,⟨(R Z1920 u103 103),Z6750,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2835 u120 120),Z7742,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z383,Z4516,Z383,Z383⟩,⟨Z1331,Z5587,Z1331,Z1331⟩,⟨(R u109 Z2121 109),Z6909,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3232⟩,⟨⟨Z568,Z4815,Z568,Z568⟩,⟨(R u29 Z1473 29),Z5742,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2315 109),(R Z7282 u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3559⟩,⟨⟨(R u20 Z993 20),Z5001,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R (R Z1658 u80 80) u128 128),Z6182,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2519 113),(R (R Z7453 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3813⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29336 ok29336)
