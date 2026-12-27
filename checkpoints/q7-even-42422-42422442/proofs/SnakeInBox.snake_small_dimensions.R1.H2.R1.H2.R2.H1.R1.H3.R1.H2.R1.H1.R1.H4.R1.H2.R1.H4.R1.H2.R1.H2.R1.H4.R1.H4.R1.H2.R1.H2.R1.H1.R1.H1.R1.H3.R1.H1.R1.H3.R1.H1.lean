import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s37786 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 7674737348549831868472) (lf 57349)) (node (lf 53328528777241) (lf 7896071238244798824472) (lf 53328528777241) (lf 53328528777241)) (node (lf 96718788228421268288241696) (lf 1153006726825377814) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8523603999) (lf 8707908114877520871436) (lf 8523603999) (lf 8523603999))) (node (node (lf 109960357789828) (lf 3506497) (lf 109960357789828) (lf 109960357789828)) (node (lf 12684992653) (lf 9371729710346070769708) (lf 12684992653) (lf 12684992653)) (node (lf 114912455614661) (lf 1130512370469748792) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577798375) (lf 8560036929110215540756) (lf 16577798375) (lf 16577798375))) (node (node (lf 83418980840616371656237074) (lf 3416479) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 6936804533563976614036) (lf 138552156323916) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510223433) (lf 1099009161364930670) (lf 6510223433) (lf 6510223433)) (node (lf 8657952873) (lf 9445831926520331796502) (lf 8657952873) (lf 8657952873))) (node (node (lf 31338296188951) (lf 117659421818926) (lf 31338296188951) (lf 31338296188951)) (node (lf 94905178124558540946620442) (lf 1153059502712422412) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510272585) (lf 9002758780282980319240) (lf 6510272585) (lf 6510272585)) (node (lf 2072701) (lf 9002758795676143108132) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2483101701) (lf 3244303) (lf 7674737355146901635140) (lf 2483101701)) (node (lf 3691372583) (lf 139648178307096) (lf 3691372583) (lf 3691372583)) (node (lf 11953940565910847266820) (lf 138004682096672) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 123709958095056) (lf 1152999578522615822) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 42333143932939) (lf 3457357) (lf 42333143932939) (lf 42333143932939)) (node (lf 11745419407) (lf 7896026214343152943150) (lf 11745419407) (lf 11745419407)) (node (lf 630859) (lf 1044942876092203076) (lf 630859) (lf 630859)) (node (lf 15638249672) (lf 9445777882225291624468) (lf 15638249672) (lf 15638249672))) (node (node (lf 117108525670533) (lf 98966247473176) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107957911) (lf 698139315229851656) (lf 101717107957911) (lf 101717107957911)) (node (lf 16309199059) (lf 5534689829625983565832) (lf 16309199059) (lf 16309199059)) (node (lf 16577880275) (lf 936839987327189024) (lf 16577880275) (lf 16577880275))) (node (node (lf 101715094462613) (lf 138550679928886) (lf 101715094462613) (lf 101715094462613)) (node (lf 9224227824150015983770) (lf 1062934733740933134) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 680011) (lf 9002893888271801679880) (lf 680011) (lf 680011)) (node (lf 9335178535360133824700) (lf 8707755005684329529380) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13221798021) (lf 3440927) (lf 9076734941847163109446) (lf 13221798021)) (node (lf 7046750217) (lf 109961632350236) (lf 7046750217) (lf 7046750217)) (node (lf 5839069255) (lf 1130517866685792292) (lf 5839069255) (lf 5839069255)) (node (lf 1876069) (lf 8781478919489890746382) (lf 1876069) (lf 1876069))) (node (node (lf 918828892453707908) (lf 3391835) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1466419) (lf 7896107283534492270646) (lf 1466419) (lf 1466419)) (node (lf 130306155323595) (lf 1071965573368102982) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315497005) (lf 6789140491931134230550) (lf 7315497005) (lf 7315497005))) (node (node (lf 84023517438318590189256710) (lf 109961632350236) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653869361651925158) (lf 1044920334828765192) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704470204565) (lf 8707538817509052563464) (lf 134704470204565) (lf 134704470204565)) (node (lf 1135041812513980596) (lf 1098986069003108384) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 33537319477269) (lf 1671244) (lf 33537319477269) (lf 33537319477269)) (node (lf 12685058221) (lf 1044920335634071572) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956932425629850) (lf 9445777875628221857800) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9408965512754617893054) (lf 9003074047650059616292) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13355786375) (lf 3457327) (lf 9445795929609149972560) (lf 13355786375)) (node (lf 1417261) (lf 95668115193886) (lf 1417261) (lf 1417261)) (node (lf 5436416071) (lf 1130517866820010022) (lf 5436416071) (lf 5436416071)) (node (lf 16443547845) (lf 9445408587055846572052) (lf 16443547845) (lf 16443547845))) (node (node (lf 5570224147) (lf 3457393) (lf 5570224147) (lf 5570224147)) (node (lf 93091568025198314593337380) (lf 7822338331533634011208) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8707854107422429315212) (lf 1130533264412213352) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1040495) (lf 7305793441184017317910) (lf 1040495) (lf 1040495))) (node (node (lf 118209782145171) (lf 123155906297886) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288719541) (lf 738675560435449868) (lf 106115288719541) (lf 106115288719541)) (node (lf 103367511432038389123694614) (lf 6125057697579801018376) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140204310323415) (lf 1099005860212703264) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 86441664369572614550798350) (lf 7895918115857467949080) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8523341871) (lf 882790749182656534) (lf 8523341871) (lf 8523341871)) (node (lf 14832804045) (lf 7231871351402665394188) (lf 14832804045) (lf 14832804045)) (node (lf 141304291885280) (lf 8560181054193896308774) (lf 141304291885280) (lf 141304291885280))))) (node (node (node (node (lf 155659) (lf 3383707) (lf 9002902921859335503928) (lf 155659)) (node (lf 10625756967207516225560) (lf 7896125281440327368728) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12953575609) (lf 137999849668640) (lf 12953575609) (lf 12953575609)) (node (lf 17114587351) (lf 6051198666989325418510) (lf 17114587351) (lf 17114587351))) (node (node (lf 1138699) (lf 3195205) (lf 1138699) (lf 1138699)) (node (lf 130303739076749) (lf 9297969755648862617644) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455614601) (lf 1130531062167699512) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911047) (lf 9002839851673342902292) (lf 16040911047) (lf 16040911047))) (node (node (lf 99516071190675) (lf 3539325) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857884217955877012) (lf 9371909876321398472788) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510223437) (lf 1153059509289091182) (lf 6510223437) (lf 6510223437)) (node (lf 7315726417) (lf 882795691481792544) (lf 7315726417) (lf 7315726417))) (node (node (lf 3825410071) (lf 100067638165556) (lf 3825410071) (lf 3825410071)) (node (lf 1548443) (lf 85221680873486) (lf 1548443) (lf 1548443)) (node (lf 6510256153) (lf 7305739390291907379208) (lf 6510256153) (lf 6510256153)) (node (lf 114852675792889672658288700) (lf 7674674287159932289060) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 2483200005) (lf 3162391) (lf 9076689904751377694788) (lf 2483200005)) (node (lf 100617059360903) (lf 94568469331996) (lf 100617059360903) (lf 100617059360903)) (node (lf 112713432342661) (lf 140747891277856) (lf 112713432342661) (lf 112713432342661)) (node (lf 140752589652176) (lf 7305649321597894688782) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 9887797121271134789636) (lf 3457359) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 16040452239) (lf 100067638165556) (lf 16040452239) (lf 16040452239)) (node (lf 128656552321162) (lf 1071964473856475204) (lf 128656552321162) (lf 128656552321162)) (node (lf 16040960235) (lf 738672804677025814) (lf 16040960235) (lf 16040960235))) (node (node (lf 7822122132367603810436) (lf 116558433779736) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135802505339063) (lf 738675560167014408) (lf 135802505339063) (lf 135802505339063)) (node (lf 16309182611) (lf 8559955857719852957704) (lf 16309182611) (lf 16309182611)) (node (lf 2007157) (lf 1153012772662198304) (lf 2007157) (lf 2007157))) (node (node (lf 84122707067016) (lf 116561118134336) (lf 84122707067016) (lf 84122707067016)) (node (lf 4362575901) (lf 1107970730014720014) (lf 4362575901) (lf 4362575901)) (node (lf 1810635) (lf 8560181037701221892104) (lf 1810635) (lf 1810635)) (node (lf 115457138711704186634616894) (lf 9445624768634053771300) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1543577607) (lf 3211553) (lf 9003056051943247773766) (lf 1543577607)) (node (lf 7046897673) (lf 9298077833243826683932) (lf 7046897673) (lf 7046897673)) (node (lf 127007083520135) (lf 1130533259848810532) (lf 127007083520135) (lf 127007083520135)) (node (lf 7852630117) (lf 7674737325460087685134) (lf 7852630117) (lf 7852630117))) (node (node (lf 3154370575) (lf 3318163) (lf 3154370575) (lf 3154370575)) (node (lf 16308936883) (lf 117659958689846) (lf 16308936883) (lf 16308936883)) (node (lf 130305886871693) (lf 1130538759688732742) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307900154029) (lf 8781388851895389683734) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 84023517546408279781031942) (lf 123155772080156) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653868811560468630) (lf 1071941932593037320) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098995421161226388) (lf 738665108095631368) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1135041811574325428) (lf 1044943972181000224) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 85837127663780156267462668) (lf 138552693194836) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16980091053) (lf 1071941933398343700) (lf 16980091053) (lf 16980091053)) (node (lf 8389402717) (lf 9076870015751124008968) (lf 8389402717) (lf 8389402717)) (node (lf 70927023841345) (lf 7231952430489609371686) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 11208417415) (lf 3391797) (lf 9076870068527682142312) (lf 11208417415)) (node (lf 11068532865973856059428) (lf 100066161770526) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 4899528713) (lf 1130533259983028262) (lf 4899528713) (lf 4899528713)) (node (lf 1892455) (lf 936830091722489876) (lf 1892455) (lf 1892455))) (node (node (lf 12013723795) (lf 3277173) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740181) (lf 9371900862525073948744) (lf 101716973740181) (lf 101716973740181)) (node (lf 5436399631) (lf 1130537662458789992) (lf 5436399631) (lf 5436399631)) (node (lf 8523735087) (lf 7674737329858134196246) (lf 8523735087) (lf 8523735087))) (node (node (lf 118209782145159) (lf 98967589650476) (lf 118209782145159) (lf 118209782145159)) (node (lf 864792845495992472) (lf 1130504670935449612) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 135804653068487) (lf 7674584199774221926408) (lf 135804653068487) (lf 135804653068487)) (node (lf 1144050111280365782) (lf 1108016358136594464) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 855771350710796430) (lf 7527046284777389129752) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575583) (lf 936833944711200790) (lf 12953575583) (lf 12953575583)) (node (lf 14832738461) (lf 7231952416195958210572) (lf 14832738461) (lf 14832738461)) (node (lf 141304291655872) (lf 8781695105466144456742) (lf 141304291655872) (lf 141304291655872))))) (node (node (node (node (lf 1204357) (lf 3260681) (lf 8781587028970692018232) (lf 1204357)) (node (lf 99517413499013) (lf 9371864807339775852568) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197728441) (lf 108862053597216) (lf 141300197728441) (lf 141300197728441)) (node (lf 6510321697) (lf 7305586271203111387150) (lf 6510321697) (lf 6510321697))) (node (node (lf 9597722763) (lf 3342661) (lf 9597722763) (lf 9597722763)) (node (lf 11142112669538808283150) (lf 7822320301741961707564) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128106595131529) (lf 1130534360702631992) (lf 128106595131529) (lf 128106595131529)) (node (lf 15503777959) (lf 9076680871163843870740) (lf 15503777959) (lf 15503777959))) (node (node (lf 117110136283283) (lf 3441023) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424767508519) (lf 138552827412566) (lf 65424767508519) (lf 65424767508519)) (node (lf 14027423944) (lf 9076428662987640897544) (lf 14027423944) (lf 14027423944)) (node (lf 1657395038999380048) (lf 1062939679260966944) (lf 1657395038999380048) (lf 1657395038999380048))) (node (node (lf 31337759285257) (lf 123157382692916) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564827) (lf 882790748645785614) (lf 1564827) (lf 1564827)) (node (lf 12691792315561036808216) (lf 8781478916191355863048) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 141304224719037) (lf 9002839860469435924516) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 10000343173) (lf 3375389) (lf 8707908145663846449220) (lf 10000343173)) (node (lf 126455515504774) (lf 7822230220953321111580) (lf 126455515504774) (lf 126455515504774)) (node (lf 117111747289221) (lf 828752501791981604) (lf 117111747289221) (lf 117111747289221)) (node (lf 1594336947366314084) (lf 9002749776382260445198) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 95118293049477) (lf 3473751) (lf 95118293049477) (lf 95118293049477)) (node (lf 131403384938639) (lf 8265042163909842763828) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162573) (lf 1107993270875504708) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943787) (lf 936831191234117654) (lf 16040943787) (lf 16040943787))) (node (node (lf 7822230220957885309060) (lf 138548666662936) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 100617327796375) (lf 828747552714588168) (lf 100617327796375) (lf 100617327796375)) (node (lf 7852433477) (lf 675614713043927048) (lf 7852433477) (lf 7852433477)) (node (lf 139104664576213) (lf 1062950674377408544) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 101165338624136) (lf 116561655005256) (lf 101165338624136) (lf 101165338624136)) (node (lf 8389107765) (lf 747682760227078164) (lf 8389107765) (lf 8389107765)) (node (lf 1827019) (lf 8560226073697495678984) (lf 1827019) (lf 1827019)) (node (lf 141304358953151) (lf 9002947946860493013028) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 2617368583) (lf 3162407) (lf 9445804931310846591046) (lf 2617368583)) (node (lf 7181033515) (lf 9371900838335818137628) (lf 7181033515) (lf 7181033515)) (node (lf 126457260597382) (lf 1153059504323035172) (lf 126457260597382) (lf 126457260597382)) (node (lf 6778560549) (lf 8781587005880947834894) (lf 6778560549) (lf 6778560549))) (node (node (lf 783713206178758790) (lf 3514795) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1482805) (lf 109964048269376) (lf 1482805) (lf 1482805)) (node (lf 130306155323533) (lf 1062963871671484496) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127393965) (lf 8560036930209727168534) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 87421443301511) (lf 94568603549726) (lf 87421443301511) (lf 87421443301511)) (node (lf 31339772813337) (lf 1107970729612066824) (lf 31339772813337) (lf 31339772813337)) (node (lf 5839151175) (lf 891787497707929608) (lf 5839151175) (lf 5839151175)) (node (lf 13798732086116386390102) (lf 1107994367903711264) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 990878240020267148) (lf 2064508) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592311) (lf 1107970730417373204) (lf 4362592311) (lf 4362592311)) (node (lf 6241820701) (lf 936825693675978764) (lf 6241820701) (lf 6241820701)) (node (lf 8658067553) (lf 8707691956389057855526) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1122313) (lf 3359035) (lf 9076897092324469669996) (lf 1122313)) (node (lf 11611234469) (lf 112160789856286) (lf 11611234469) (lf 11611234469)) (node (lf 44535120437257) (lf 1130537658029604902) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 1107966880112705556) (lf 7047274535) (lf 7047274535))) (node (node (lf 1220629) (lf 3277175) (lf 1220629) (lf 1220629)) (node (lf 103916265447589) (lf 139651399532616) (lf 103916265447589) (lf 103916265447589)) (node (lf 12322920488879407054918) (lf 1153059508886437992) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 1144045712696983726) (lf 9445669796933746163734) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7896026202252887867526) (lf 1409068) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105565532897432) (lf 1044920335097200652) (lf 105565532897432) (lf 105565532897432)) (node (lf 999917328870719638) (lf 9076536749378697986056) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1144050110474928310) (lf 1153056753127964704) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 8191210140077751713934) (lf 9371720692151699734552) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325175) (lf 1062934734277804054) (lf 17114325175) (lf 17114325175)) (node (lf 794719) (lf 8707691942095406694412) (lf 794719) (lf 794719)) (node (lf 3195139) (lf 9003074048749571244070) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 80273610948740) (lf 3244301) (lf 8781713129760258621496) (lf 80273610948740)) (node (lf 125355869642884) (lf 117657945423896) (lf 125355869642884) (lf 125355869642884)) (node (lf 1613893) (lf 138004279394336) (lf 1613893) (lf 1613893)) (node (lf 106390194929471084095471648) (lf 891790796242812942) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 13624270987) (lf 3260743) (lf 13624270987) (lf 13624270987)) (node (lf 11745452199) (lf 117659287601196) (lf 11745452199) (lf 11745452199)) (node (lf 1044945627757707400) (lf 1153059505665212472) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 128108541542600) (lf 9002902902068126203924) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 99516071190661) (lf 85772107743256) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424633159703) (lf 139654889193596) (lf 65424633159703) (lf 65424633159703)) (node (lf 5839167571) (lf 6124958618387998687240) (lf 5839167571) (lf 5839167571)) (node (lf 7852679251) (lf 1153011673150554144) (lf 7852679251) (lf 7852679251))) (node (node (lf 2214797321) (lf 105565330604086) (lf 2214797321) (lf 2214797321)) (node (lf 2056371) (lf 936833944174329870) (lf 2056371) (lf 2056371)) (node (lf 1549291054011318296) (lf 7305793433487435923464) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 9445872513900345131228) (lf 8560172045895129923620) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 11074117765) (lf 3490077) (lf 9076861041537218084932) (lf 11074117765)) (node (lf 2617548809) (lf 100066027552796) (lf 2617548809) (lf 2617548809)) (node (lf 1026932878649892996) (lf 1130512369127571492) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1925351) (lf 8781397854696597929998) (lf 1925351) (lf 1925351))) (node (node (lf 774704907278172292) (lf 3277145) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1425580) (lf 117659824472116) (lf 1425580) (lf 1425580)) (node (lf 100344827885064449117683724) (lf 1044943975603830854) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8389501035) (lf 1098960780235374614) (lf 8389501035) (lf 8389501035))) (node (node (lf 47832447000599) (lf 95667980976156) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802505322663) (lf 891797947497889800) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704470319301) (lf 7231799291609604079624) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664461493) (lf 891820483057057824) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1302683) (lf 138551887888456) (lf 1302683) (lf 1302683)) (node (lf 12953559221) (lf 882790749048438804) (lf 12953559221) (lf 12953559221)) (node (lf 2056403) (lf 8707908112678497615880) (lf 2056403) (lf 2056403)) (node (lf 9445881521099734106334) (lf 8781695104366632828964) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4765048839) (lf 3440941) (lf 9076843033735778336848) (lf 4765048839)) (node (lf 11745452171) (lf 139648446742556) (lf 11745452171) (lf 11745452171)) (node (lf 44535120453701) (lf 1130511269750145062) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241445) (lf 8781695092272004923406) (lf 15638241445) (lf 15638241445))) (node (node (lf 95668115988614) (lf 3309923) (lf 95668115988614) (lf 95668115988614)) (node (lf 64325255864357) (lf 9371909865326282195008) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707854109071898132676) (lf 1130537660848177232) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135037413930401964) (lf 8560117995003019984918) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 118207768879239) (lf 105563719991326) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362543157) (lf 698139315498287116) (lf 4362543157) (lf 4362543157)) (node (lf 5839052823) (lf 1071931485487104008) (lf 5839052823) (lf 5839052823)) (node (lf 13798732086115580952630) (lf 1098992666072973344) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 1302559) (lf 7895909108658213191704) (lf 1302559) (lf 1302559)) (node (lf 4228309039) (lf 747682760361295894) (lf 4228309039) (lf 4228309039)) (node (lf 15101305045) (lf 7305649320498383061004) (lf 15101305045) (lf 15101305045)) (node (lf 141304359002337) (lf 7305793449980110340134) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 110511187370119) (lf 3350935) (lf 110511187370119) (lf 110511187370119)) (node (lf 130303739125901) (lf 117658348077086) (lf 130303739125901) (lf 130303739125901)) (node (lf 7047094345) (lf 1153059504457252902) (lf 7047094345) (lf 7047094345)) (node (lf 7986798663) (lf 8560027921910960783380) (lf 7986798663) (lf 7986798663))) (node (node (lf 46732801155093) (lf 3187075) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702591025301) (lf 9371900864724097204300) (lf 134702591025301) (lf 134702591025301)) (node (lf 12322920488879407022094) (lf 1130537662727225452) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 1144045712696983726) (lf 9445777883324803252246) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 18143619768341) (lf 105564793733166) (lf 18143619768341) (lf 18143619768341)) (node (lf 499755) (lf 1130534357749841932) (lf 499755) (lf 499755)) (node (lf 9076798001593970114710) (lf 7305658325498614562824) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072827) (lf 7674593222366639472676) (lf 2072827) (lf 2072827))) (node (node (lf 35736342749209) (lf 98966247473176) (lf 35736342749209) (lf 35736342749209)) (node (lf 9371810785588483047582) (lf 1098963531296833558) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 8523604055) (lf 8560226075896518934540) (lf 8523604055) (lf 8523604055)) (node (lf 3318163) (lf 7674728341350577111096) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90117) (lf 3482023) (lf 8560181064089500958776) (lf 90117)) (node (lf 53330676293661) (lf 105563317338136) (lf 53330676293661) (lf 53330676293661)) (node (lf 11806492703664705601568) (lf 1153059503383511062) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15101321431) (lf 9076842996352382992396) (lf 15101321431) (lf 15101321431))) (node (node (lf 900803497552822404) (lf 3522881) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 15906349229) (lf 7084360466799689891884) (lf 15906349229) (lf 15906349229)) (node (lf 128106595147973) (lf 936849887965347896) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 7231952420594004721684) (lf 15638257863) (lf 15638257863))) (node (node (lf 83418980840614172431630340) (lf 3441021) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857885867424759972) (lf 139651667968076) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 663625) (lf 1130537662861443182) (lf 663625) (lf 663625)) (node (lf 7449944145) (lf 9445840933719586553878) (lf 7449944145) (lf 7449944145))) (node (node (lf 2214797335) (lf 1425454) (lf 2214797335) (lf 2214797335)) (node (lf 1564861) (lf 698139315632504846) (lf 1564861) (lf 1564861)) (node (lf 6510272537) (lf 9076545756577952743432) (lf 6510272537) (lf 6510272537)) (node (lf 70926889558125) (lf 9445480653445977653284) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 4630585349) (lf 3195157) (lf 8560181070686570725444) (lf 4630585349)) (node (lf 3154436103) (lf 9372080980121890029592) (lf 3154436103) (lf 3154436103)) (node (lf 11953940565911115702276) (lf 134150821412896) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 140752589668572) (lf 6125057700878335901710) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 42334217805837) (lf 3490125) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040452263) (lf 139649654702126) (lf 16040452263) (lf 16040452263)) (node (lf 15772262603) (lf 1130531062973005892) (lf 15772262603) (lf 15772262603)) (node (lf 15638233288) (lf 9076861015148939018260) (lf 15638233288) (lf 15638233288))) (node (node (lf 117110136348821) (lf 100065759117336) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802102669491) (lf 1130484879457419272) (lf 135802102669491) (lf 135802102669491)) (node (lf 14295916691) (lf 666607513789169672) (lf 14295916691) (lf 14295916691)) (node (lf 16577880243) (lf 1044926379994693664) (lf 16577880243) (lf 16577880243))) (node (node (lf 101715094462601) (lf 139650191573046) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548349) (lf 1071941932995690510) (lf 1548349) (lf 1548349)) (node (lf 104576584825608356753915930) (lf 9076680864566774104072) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2089087) (lf 8781541981979301953572) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7231862348606289805445) (lf 3473695) (lf 9445669823322025230406) (lf 7231862348606289805445)) (node (lf 3825508361) (lf 7822338307344378200092) (lf 3825508361) (lf 3825508361)) (node (lf 12027736550504451858438) (lf 1044925283906158628) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7315726437) (lf 7305793436785970806798) (lf 7315726437) (lf 7315726437))) (node (node (lf 1171471) (lf 3473755) (lf 1171471) (lf 1171471)) (node (lf 3691421747) (lf 109963377180726) (lf 3691421747) (lf 3691421747)) (node (lf 114912724082829) (lf 1130534361642156102) (lf 114912724082829) (lf 114912724082829)) (node (lf 68726792233005) (lf 7305649325995941199894) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 84023517546408279848181778) (lf 112160655638556) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 9076653869361651925142) (lf 1130531058946473992) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269653364932) (lf 8781325793804024987656) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1135041812513849524) (lf 1107993268392067104) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 51129505521685) (lf 138552156323916) (lf 51129505521685) (lf 51129505521685)) (node (lf 12685058205) (lf 1130531059751780372) (lf 12685058205) (lf 12685058205)) (node (lf 1810525) (lf 8781713103371979554824) (lf 1810525) (lf 1810525)) (node (lf 2105473) (lf 9076861023945032040484) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10134610055) (lf 3506479) (lf 9076870055333542608976) (lf 10134610055)) (node (lf 59926403964941) (lf 9371729702649489375262) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729796874311) (lf 1044926383417786406) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547813) (lf 828743699054985236) (lf 16443547813) (lf 16443547813))) (node (node (lf 10134659219) (lf 3482023) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 7896161336625625464904) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8707854109071898083468) (lf 1071984265065775208) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735087) (lf 8560172038198548529174) (lf 8523735087) (lf 8523735087))) (node (node (lf 100615985488007) (lf 1294366) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107974297) (lf 747682759690207244) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804116164807) (lf 6789140484234552836104) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310323383) (lf 1108013059601661984) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 86441664369572064459407374) (lf 86871619387416) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523341855) (lf 1130511268676403222) (lf 8523341855) (lf 8523341855)) (node (lf 16980353237) (lf 7305658327697637818380) (lf 16980353237) (lf 16980353237)) (node (lf 141304291885248) (lf 9002902911963730853926) (lf 141304291885248) (lf 141304291885248))))) (node (node (node (node (lf 1161938600137375748) (lf 3178761) (lf 9076689898154307928120) (lf 1161938600137375748)) (node (lf 1351717) (lf 8265060162915189489688) (lf 1351717) (lf 1351717)) (node (lf 141300197744825) (lf 101165472088096) (lf 141300197744825) (lf 141300197744825)) (node (lf 14967038111) (lf 675618011578810382) (lf 14967038111) (lf 14967038111))) (node (node (lf 1006739467) (lf 3227973) (lf 1006739467) (lf 1006739467)) (node (lf 8707709974640019669132) (lf 100067101294636) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595147913) (lf 1062950677531951160) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911015) (lf 9445561709443177447444) (lf 16040911015) (lf 16040911015))) (node (node (lf 117108257235091) (lf 3359103) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857885867424645268) (lf 138552693194836) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510223433) (lf 1130538762775740532) (lf 6510223433) (lf 6510223433)) (node (lf 8657936465) (lf 891802890870751264) (lf 8657936465) (lf 8657936465))) (node (node (lf 18143619751945) (lf 105565196386356) (lf 18143619751945) (lf 18143619751945)) (node (lf 2056381) (lf 738675560569667598) (lf 2056381) (lf 2056381)) (node (lf 5704851481) (lf 7674674271766769500168) (lf 5704851481) (lf 5704851481)) (node (lf 114852675792889672121417788) (lf 8560118002699601379364) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 4630683653) (lf 3227927) (lf 8560226106682844512324) (lf 4630683653)) (node (lf 127005875364007) (lf 9297933718055750565916) (lf 127005875364007) (lf 127005875364007)) (node (lf 125908377215173) (lf 140754333728800) (lf 125908377215173) (lf 125908377215173)) (node (lf 843877) (lf 7674584203072756809742) (lf 843877) (lf 843877))) (node (node (lf 95118293049483) (lf 3539279) (lf 95118293049483) (lf 95118293049483)) (node (lf 96218744414351) (lf 105565196386356) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679437) (lf 1130534361507938372) (lf 1679437) (lf 1679437)) (node (lf 15906726091) (lf 747680004065984534) (lf 15906726091) (lf 15906726091))) (node (node (lf 7822230220957885309074) (lf 117657945423896) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 101717107859607) (lf 1130493675550572552) (lf 101717107859607) (lf 101717107859607)) (node (lf 1089988771796639890) (lf 9002677715489687502856) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 68727329169461) (lf 891813885987192864) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 101165338640532) (lf 123158187999296) (lf 101165338640532) (lf 101165338640532)) (node (lf 8389140541) (lf 698140415546802196) (lf 8389140541) (lf 8389140541)) (node (lf 2056413) (lf 8707754990291166740488) (lf 2056413) (lf 2056413)) (node (lf 115457138711704186097745982) (lf 8560226089090658467876) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 2617319431) (lf 3244321) (lf 9076843028238220197958) (lf 2617319431)) (node (lf 1400875) (lf 9371864809538799108124) (lf 1400875) (lf 1400875)) (node (lf 127008023044231) (lf 1071946881670430756) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315693637) (lf 8560181040999756775438) (lf 7315693637) (lf 7315693637))) (node (node (lf 9961448981879698046982) (lf 3375457) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12282388627) (lf 9371909859828724056118) (lf 12282388627) (lf 12282388627)) (node (lf 121510062301381) (lf 1153059506604736582) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104127590605) (lf 9445471638550141501462) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 87421443301523) (lf 1277980) (lf 87421443301523) (lf 87421443301523)) (node (lf 1515577) (lf 1130534357481406472) (lf 1515577) (lf 1515577)) (node (lf 9003002017000365523092) (lf 747672307484590088) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023543) (lf 1062958370958917664) (lf 2023543) (lf 2023543))) (node (node (lf 103914386137229) (lf 123159664394326) (lf 103914386137229) (lf 103914386137229)) (node (lf 16980091037) (lf 1130534358286712852) (lf 16980091037) (lf 16980091037)) (node (lf 6510321693) (lf 9445831918823750402056) (lf 6510321693) (lf 6510321693)) (node (lf 8658083937) (lf 7305739406784581795878) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 13355901063) (lf 3424565) (lf 9445831971600308535400) (lf 13355901063)) (node (lf 11068532857727317475340) (lf 105563719991326) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57729259986953) (lf 1071947981182058534) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449944167) (lf 1044916484389994516) (lf 7449944167) (lf 7449944167))) (node (node (lf 14161207443) (lf 3309941) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025331) (lf 117661166649416) (lf 134702591025331) (lf 134702591025331)) (node (lf 7449747471) (lf 1108013062084804712) (lf 7449747471) (lf 7449747471)) (node (lf 140203773485231) (lf 8560181045397803286550) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 6715326495144419672198) (lf 100067101294636) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105565532897460) (lf 882790748511567884) (lf 105565532897460) (lf 105565532897460)) (node (lf 122609976533143) (lf 8560027915313891016712) (lf 122609976533143) (lf 122609976533143)) (node (lf 1144050111280365750) (lf 1153052355081388064) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 999886538786652302) (lf 7895981166252251250712) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17114341567) (lf 1130517865746268182) (lf 17114341567) (lf 17114341567)) (node (lf 16980353181) (lf 7305739392490930634764) (lf 16980353181) (lf 16980353181)) (node (lf 141304157438144) (lf 9003056034351061729318) (lf 141304157438144) (lf 141304157438144))))) (node (node (node (node (lf 1138823) (lf 3326217) (lf 8707908139066776682552) (lf 1138823)) (node (lf 125906229502117) (lf 7896161310237346398232) (lf 125906229502117) (lf 125906229502117)) (node (lf 17248559293) (lf 138001997414432) (lf 17248559293) (lf 17248559293)) (node (lf 70925010313297) (lf 8781325797102559870990) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 11476770955) (lf 3162439) (lf 11476770955) (lf 11476770955)) (node (lf 11142328842320922066958) (lf 109962706092076) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 128107132035209) (lf 1130537659237564472) (lf 128107132035209) (lf 128107132035209)) (node (lf 9076870068535266164902) (lf 8560181044298291658772) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 86321931657349) (lf 3473791) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424767508503) (lf 139652339056726) (lf 65424767508503) (lf 65424767508503)) (node (lf 15034097868) (lf 9445363544462503018504) (lf 15034097868) (lf 15034097868)) (node (lf 1657395038999347280) (lf 1071946878649925664) (lf 1657395038999347280) (lf 1657395038999347280))) (node (node (lf 1677893641) (lf 1474612) (lf 1677893641) (lf 1677893641)) (node (lf 2056383) (lf 1130511268139532302) (lf 2056383) (lf 2056383)) (node (lf 1549291054145634328) (lf 9002839845076273135624) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 141304224653501) (lf 9445561718239270469668) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 11074084997) (lf 3391773) (lf 9003056050843736145988) (lf 11074084997)) (node (lf 126456052375686) (lf 8264952078723155656732) (lf 126456052375686) (lf 126456052375686)) (node (lf 125907840311429) (lf 1130504672546062372) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892581) (lf 9076536752677232869390) (lf 1892581) (lf 1892581))) (node (node (lf 112710479093893) (lf 3178841) (lf 112710479093893) (lf 112710479093893)) (node (lf 8781505959233624260750) (lf 7822338320538517733428) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928551661581) (lf 1130538759554515012) (lf 59928551661581) (lf 59928551661581)) (node (lf 15772246187) (lf 1044917583901622294) (lf 15772246187) (lf 15772246187))) (node (node (lf 1237015) (lf 139648178307096) (lf 1237015) (lf 1237015)) (node (lf 135801968418983) (lf 1130504670667014152) (lf 135801968418983) (lf 135801968418983)) (node (lf 5704818709) (lf 6051207670890045292552) (lf 5704818709) (lf 5704818709)) (node (lf 139104664576181) (lf 1071957873766367264) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 237595) (lf 117661166649416) (lf 237595) (lf 237595)) (node (lf 4094009373) (lf 1130494775867523092) (lf 4094009373) (lf 4094009373)) (node (lf 2056415) (lf 8707800026287440527368) (lf 2056415) (lf 2056415)) (node (lf 141304358887647) (lf 9076734923155465437220) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 4764852231) (lf 3260711) (lf 9076897071433748742214) (lf 4764852231)) (node (lf 11745468587) (lf 117658213859356) (lf 11745468587) (lf 11745468587)) (node (lf 1035945575462789254) (lf 828753601303609382) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15906709733) (lf 9076734911060837531662) (lf 15906709733) (lf 15906709733))) (node (node (lf 86871016292486) (lf 3539297) (lf 86871016292486) (lf 86871016292486)) (node (lf 31339638579237) (lf 112163071557696) (lf 31339638579237) (lf 31339638579237)) (node (lf 130306960629957) (lf 1130533262801600592) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135037413930598604) (lf 9445480645749396258838) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 100615985504407) (lf 95668115193886) (lf 100615985504407) (lf 100615985504407)) (node (lf 4362543159) (lf 1130538755527983112) (lf 4362543159) (lf 4362543159)) (node (lf 5839151127) (lf 936823494652723208) (lf 5839151127) (lf 5839151127)) (node (lf 13798732086116386390070) (lf 1153030364848504864) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 990895282651873428) (lf 2080894) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362592303) (lf 1153059503249293332) (lf 4362592303) (lf 4362592303)) (node (lf 8389369933) (lf 1062926485121400844) (lf 8389369933) (lf 8389369933)) (node (lf 8658067521) (lf 8781478932684030279718) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4899020805) (lf 3391803) (lf 9076897093423981297774) (lf 4899020805)) (node (lf 11611234445) (lf 9298077834343338311710) (lf 11611234445) (lf 11611234445)) (node (lf 7047028805) (lf 1107976778201088038) (lf 7047028805) (lf 7047028805)) (node (lf 7986864231) (lf 7231862348601457147924) (lf 7986864231) (lf 7986864231))) (node (node (lf 15944596496403) (lf 3309943) (lf 15944596496403) (lf 15944596496403)) (node (lf 103916265447573) (lf 8265096220299510841420) (lf 103916265447573) (lf 103916265447573)) (node (lf 12322848423588385046542) (lf 1071986464089030764) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 131407344877742) (lf 8707908120375079010326) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7896026205551489900678) (lf 138550008840236) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 105565532881048) (lf 1130531059214909452) (lf 105565532881048) (lf 105565532881048)) (node (lf 1108007568553951382) (lf 9445471630853560107016) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9372058511608756486326) (lf 6789149506826970382372) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 18144022470681) (lf 7895990173451506008088) (lf 18144022470681) (lf 18144022470681)) (node (lf 12819226783) (lf 1130533258909286422) (lf 12819226783) (lf 12819226783)) (node (lf 8523620447) (lf 7305793435686459179020) (lf 8523620447) (lf 8523620447)) (node (lf 3219847) (lf 9076861025044543668262) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1089541) (lf 3260685) (lf 9076861034940148318264) (lf 1089541)) (node (lf 125356406513796) (lf 9298122867041077215256) (lf 125356406513796) (lf 125356406513796)) (node (lf 11953940565911115726917) (lf 129752774836256) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 141302345490641) (lf 936826793187606542) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 13624500363) (lf 3293511) (lf 13624500363) (lf 13624500363)) (node (lf 11745452175) (lf 123156845821996) (lf 11745452175) (lf 11745452175)) (node (lf 1044949476249747592) (lf 891820488761327684) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15638249700) (lf 8707908119275567382548) (lf 15638249700) (lf 15638249700))) (node (node (lf 117108257235077) (lf 86871619387416) (lf 117108257235077) (lf 117108257235077)) (node (lf 93696104730989123407855654) (lf 698134917183275016) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7718215763) (lf 8559928836122088685576) (lf 7718215763) (lf 7718215763)) (node (lf 16577896691) (lf 828753594659684384) (lf 16577896691) (lf 16577896691))) (node (node (lf 3825475609) (lf 112162400469046) (lf 3825475609) (lf 3825475609)) (node (lf 1400987) (lf 1130517865209397262) (lf 1400987) (lf 1400987)) (node (lf 778333) (lf 7674728314962298044424) (lf 778333) (lf 778333)) (node (lf 9445872513900345131196) (lf 8781532974780047196196) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 13221601413) (lf 3522845) (lf 9076870048736472842308) (lf 13221601413)) (node (lf 7046750245) (lf 9297978754052024352796) (lf 7046750245) (lf 7046750245)) (node (lf 1026937276696404100) (lf 936838887815544859) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1990887) (lf 7305739393590442262542) (lf 1990887) (lf 1990887))) (node (node (lf 918820095354028164) (lf 3293529) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12886327468) (lf 138550545711156) (lf 12886327468) (lf 12886327468)) (node (lf 100344827939109294114947084) (lf 1130531063107223622) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792478797) (lf 1107967979624333334) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 30238650327059) (lf 98966515908636) (lf 30238650327059) (lf 30238650327059)) (node (lf 135802505322647) (lf 1130512367248523272) (lf 135802505322647) (lf 135802505322647)) (node (lf 117112149942421) (lf 7305586267904576503816) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664330421) (lf 936856480001851424) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1269907) (lf 116561923440716) (lf 1269907) (lf 1269907)) (node (lf 12953559213) (lf 1130511268542185492) (lf 12953559213) (lf 12953559213)) (node (lf 1728667) (lf 8781695088973470040072) (lf 1728667) (lf 1728667)) (node (lf 9445881521099734106302) (lf 9003056033251550101540) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 9597689991) (lf 3457325) (lf 9445777915210640457808) (lf 9597689991)) (node (lf 15772016811) (lf 7527046288075924013086) (lf 15772016811) (lf 15772016811)) (node (lf 4899528773) (lf 891803996086911014) (lf 4899528773) (lf 4899528773)) (node (lf 16443613413) (lf 9076861011850404134926) (lf 16443613413) (lf 16443613413))) (node (node (lf 783713206178758790) (lf 3285391) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64325255864341) (lf 123158187999296) (lf 64325255864341) (lf 64325255864341)) (node (lf 8117504253868195217548) (lf 1130538760359821392) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298226494919463764140) (lf 8781478923887937257494) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 118209782161559) (lf 109961766567966) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737953542169) (lf 1130484879725854732) (lf 35737953542169) (lf 35737953542169)) (node (lf 7986667543) (lf 1098953083653980168) (lf 7986667543) (lf 7986667543)) (node (lf 140204310421719) (lf 1107999865461932064) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 18144022421519) (lf 85772107743256) (lf 18144022421519) (lf 18144022421519)) (node (lf 4228309023) (lf 1130494776001740822) (lf 4228309023) (lf 4228309023)) (node (lf 15101305037) (lf 7674584201973245181964) (lf 15101305037) (lf 15101305037)) (node (lf 141304359002305) (lf 7674728331454972461094) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 110511187370117) (lf 3375425) (lf 110511187370117) (lf 110511187370117)) (node (lf 12684992677) (lf 123155906297886) (lf 12684992677) (lf 12684992677)) (node (lf 5436416009) (lf 882806692436803640) (lf 5436416009) (lf 5436416009)) (node (lf 7986798631) (lf 8707601874500905631764) (lf 7986798631) (lf 7986798631))) (node (node (lf 29139004465157) (lf 3219847) (lf 29139004465157) (lf 29139004465157)) (node (lf 103915996881045) (lf 8265105227498765598796) (lf 103915996881045) (lf 103915996881045)) (node (lf 1712209) (lf 1108015261108060268) (lf 1712209) (lf 1712209)) (node (lf 7449976937) (lf 9076861016248450646038) (lf 7449976937) (lf 7449976937))) (node (node (lf 13745439023113) (lf 109962840309806) (lf 13745439023113) (lf 13745439023113)) (node (lf 516147) (lf 1098963530625744908) (lf 516147) (lf 516147)) (node (lf 6510272597) (lf 7674593206973476683784) (lf 6510272597) (lf 6510272597)) (node (lf 2089211) (lf 8560036937906308562980) (lf 2089211) (lf 2089211))) (node (node (lf 53328528793625) (lf 7527091320773662916632) (lf 53328528793625) (lf 53328528793625)) (node (lf 1581121) (lf 1130537656955863062) (lf 1581121) (lf 1581121)) (node (lf 6376054815) (lf 8707800028486463782924) (lf 6376054815) (lf 6376054815)) (node (lf 3326211) (lf 8560172056890246201400) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 8707755016679445807160) (lf 155653)) (node (lf 53330676293657) (lf 7822320290746845429784) (lf 53330676293657) (lf 53330676293657)) (node (lf 11806492703664705568800) (lf 90170355646496) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 17114603743) (lf 9445777877827245113356) (lf 17114603743) (lf 17114603743))) (node (node (lf 109961364447366) (lf 3547567) (lf 109961364447366) (lf 109961364447366)) (node (lf 15906218125) (lf 7527082324569524437036) (lf 15906218125) (lf 15906218125)) (node (lf 110514274869385) (lf 1130517868027969592) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257831) (lf 7305739396888977145876) (lf 15638257831) (lf 15638257831))) (node (node (lf 83418980840616371656237060) (lf 3473789) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9002857885867424759956) (lf 117661971955796) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 794705) (lf 1108016360619688046) (lf 794705) (lf 794705)) (node (lf 8657952849) (lf 747687700647411744) (lf 8657952849) (lf 8657952849))) (node (node (lf 31337759301641) (lf 138550143057966) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548467) (lf 698140415144149006) (lf 1548467) (lf 1548467)) (node (lf 5839069209) (lf 9445480638052814864392) (lf 5839069209) (lf 5839069209)) (node (lf 114852675792889672658419804) (lf 7231952429390097743908) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1409392645) (lf 3277077) (lf 8707755023276515573828) (lf 1409392645)) (node (lf 6912598055) (lf 86871887822876) (lf 6912598055) (lf 6912598055)) (node (lf 117111747322053) (lf 135250333057056) (lf 117111747322053) (lf 117111747322053)) (node (lf 1153045214564942032) (lf 6789140487533087719438) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 9887797112474035109892) (lf 3359055) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12819226767) (lf 7896026217641687826484) (lf 12819226767) (lf 12819226767)) (node (lf 13758980235) (lf 1062957274601717828) (lf 13758980235) (lf 13758980235)) (node (lf 1925227) (lf 9076870022348193775636) (lf 1925227) (lf 1925227))) (node (node (lf 117110136283269) (lf 105563317338136) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015777091751) (lf 698140414741495816) (lf 105015777091751) (lf 105015777091751)) (node (lf 16309215443) (lf 6789068426640514777096) (lf 16309215443) (lf 16309215443)) (node (lf 16309182643) (lf 1098969576328445984) (lf 16309182643) (lf 16309182643))) (node (node (lf 101715094446217) (lf 109964048269376) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362575925) (lf 1130534357884059662) (lf 4362575925) (lf 4362575925)) (node (lf 1827037) (lf 9445615746041636225032) (lf 1827037) (lf 1827037)) (node (lf 70927023792239) (lf 9002902910864219226148) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 1105927) (lf 3490079) (lf 8707908146763358076998) (lf 1105927)) (node (lf 7046897701) (lf 8265060165114212745244) (lf 7046897701) (lf 7046897701)) (node (lf 127008023060679) (lf 1130531060825522212) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852597349) (lf 8560172033800502018062) (lf 7852597349) (lf 7852597349))) (node (node (lf 2080497675) (lf 3490139) (lf 2080497675) (lf 2080497675)) (node (lf 12282405043) (lf 112162400469046) (lf 12282405043) (lf 12282405043)) (node (lf 130305886871749) (lf 1130537660177088582) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127639757) (lf 7674584207470803320854) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 84023517546404981246148614) (lf 116558702215196) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076626847213796245654) (lf 1062934733338279944) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 990909030104334484) (lf 9076473698983914684424) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1103514964915290292) (lf 1153029265336860704) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 85837127663781805736280084) (lf 139651667968076) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980091061) (lf 1062934734143586324) (lf 16980091061) (lf 16980091061)) (node (lf 6510321749) (lf 9076861008551869251592) (lf 6510321749) (lf 6510321749)) (node (lf 8658083965) (lf 9076870031144286797860) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 11208351879) (lf 3522863) (lf 8781713156148537688168) (lf 11208351879)) (node (lf 59926403915789) (lf 98966650126366) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120453641) (lf 1130531060959739942) (lf 44535120453641) (lf 44535120453641)) (node (lf 15369543845) (lf 882786895388737556) (lf 15369543845) (lf 15369543845))) (node (node (lf 12013707411) (lf 3178869) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593222676) (lf 116561655005256) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7449747531) (lf 1130534363923857512) (lf 7449747531) (lf 7449747531)) (node (lf 909359) (lf 9076680872263355498518) (lf 909359) (lf 909359))) (node (node (lf 118208171532423) (lf 138549069316126) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288719513) (lf 1130494775330652172) (lf 106115288719513) (lf 106115288719513)) (node (lf 118211661586583) (lf 7231862342004387381256) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310192311) (lf 1153049056546455584) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 105014031999119) (lf 9297870665461944008728) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953575607) (lf 891797948437413910) (lf 12953575607) (lf 12953575607)) (node (lf 14832803997) (lf 8560036924712169029644) (lf 14832803997) (lf 14832803997)) (node (lf 1157564759124213952) (lf 8560226090190170095654) (lf 1157564759124213952) (lf 1157564759124213952))))) (node (node (node (node (lf 1106053) (lf 3211529) (lf 8560226100085774745656) (lf 1106053)) (node (lf 3557138469) (lf 112160387203096) (lf 3557138469) (lf 3557138469)) (node (lf 17248559295) (lf 138001057775648) (lf 17248559295) (lf 17248559295)) (node (lf 17114587295) (lf 6051207674188580175886) (lf 17114587295) (lf 17114587295))) (node (node (lf 2885804043) (lf 3260741) (lf 2885804043) (lf 2885804043)) (node (lf 1433647) (lf 105564659515436) (lf 1433647) (lf 1433647)) (node (lf 128107132035269) (lf 1130533261190987832) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781959) (lf 7305793440084505690132) (lf 16577781959) (lf 16577781959))) (node (node (lf 99516339626131) (lf 3383707) (lf 99516339626131) (lf 99516339626131)) (node (lf 1499191) (lf 139652204838996) (lf 1499191) (lf 1499191)) (node (lf 123709085556937) (lf 1153059509691744372) (lf 123709085556937) (lf 123709085556937)) (node (lf 8657903697) (lf 936838887815544864) (lf 8657903697) (lf 8657903697))) (node (node (lf 31338296188949) (lf 112162266251316) (lf 31338296188949) (lf 31338296188949)) (node (lf 1564851) (lf 747682759824424974) (lf 1564851) (lf 1564851)) (node (lf 6510157849) (lf 8560117987306438590472) (lf 6510157849) (lf 6510157849)) (node (lf 114852565098911132447113276) (lf 8707691955289546227748) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4630814725) (lf 3277079) (lf 8707800059272789360708) (lf 4630814725)) (node (lf 100067236438150) (lf 95667980976156) (lf 100067236438150) (lf 100067236438150)) (node (lf 117111478853765) (lf 747687708499165220) (lf 117111478853765) (lf 117111478853765)) (node (lf 942181) (lf 8560027918612425900046) (lf 942181) (lf 942181))) (node (node (lf 112710479093899) (lf 3408215) (lf 112710479093899) (lf 112710479093899)) (node (lf 131403384971431) (lf 9298023803242437673012) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928820162629) (lf 1098986071620747332) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726059) (lf 828744798566613014) (lf 15906726059) (lf 15906726059))) (node (node (lf 7822230218758660702340) (lf 123155503644696) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135802102669479) (lf 747682759421771784) (lf 135802102669479) (lf 135802102669479)) (node (lf 1744981) (lf 9076464691784659927048) (lf 1744981) (lf 1744981)) (node (lf 13724936101522781798484) (lf 936849882931986464) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 828746454143238280) (lf 1572928) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4094074925) (lf 85222083526676) (lf 4094074925) (lf 4094074925)) (node (lf 1810587) (lf 9076689871766028861448) (lf 1810587) (lf 1810587)) (node (lf 115457101795695841518534718) (lf 8707800041680603316260) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4764803079) (lf 3195173) (lf 9445777909713082318918) (lf 4764803079)) (node (lf 3154485291) (lf 116558702215196) (lf 3154485291) (lf 3154485291)) (node (lf 126458200129735) (lf 1107975678689460260) (lf 126458200129735) (lf 126458200129735)) (node (lf 7852564549) (lf 8781541969884674048014) (lf 7852564549) (lf 7852564549))) (node (node (lf 96217938911371) (lf 3408225) (lf 96217938911371) (lf 96217938911371)) (node (lf 16308953267) (lf 138550679928886) (lf 16308953267) (lf 16308953267)) (node (lf 130306155323589) (lf 1044949473161969744) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127590573) (lf 6789149499130388987926) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 100615582834835) (lf 138548935098396) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737953558581) (lf 1098963530357309448) (lf 35737953558581) (lf 35737953558581)) (node (lf 1098999269653250196) (lf 828737101985218568) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 69826975260759) (lf 1071965570347876384) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 121506572181645) (lf 1753174) (lf 121506572181645) (lf 121506572181645)) (node (lf 9298023808193998979228) (lf 1098963531162615828) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6241820749) (lf 9445840926023005159432) (lf 6241820749) (lf 6241820749)) (node (lf 8658083905) (lf 7674674288259443916838) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 13356032135) (lf 3359031) (lf 9445840978799563292776) (lf 13356032135)) (node (lf 11068532865973856059404) (lf 109961766567966) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 5436416069) (lf 1130534359494672422) (lf 5436416069) (lf 5436416069)) (node (lf 7986815079) (lf 1062930883167911956) (lf 7986815079) (lf 7986815079))) (node (node (lf 14161436819) (lf 3162487) (lf 14161436819) (lf 14161436819)) (node (lf 99517816152213) (lf 123158724870216) (lf 99517816152213) (lf 99517816152213)) (node (lf 7449698319) (lf 1130538761970434152) (lf 7449698319) (lf 7449698319)) (node (lf 140203773452463) (lf 9445624760937472376854) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7895918115861830975622) (lf 105564659515436) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 864792845495992472) (lf 1130512367516958732) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 135804116066455) (lf 8707601867903835865096) (lf 135804116066455) (lf 135804116066455)) (node (lf 1144050111280234678) (lf 1108019656671526944) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 999903581552459926) (lf 94568200896536) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819292335) (lf 1044920335768289302) (lf 12819292335) (lf 12819292335)) (node (lf 1826911) (lf 7674674273965792755724) (lf 1826911) (lf 1826911)) (node (lf 3162371) (lf 9076843010646034153510) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204359) (lf 3178765) (lf 8781695115361749106744) (lf 1204359)) (node (lf 98967590576260) (lf 8265096191712208519192) (lf 98967590576260) (lf 98967590576260)) (node (lf 17248559289) (lf 114359611818016) (lf 17248559289) (lf 17248559289)) (node (lf 6510223393) (lf 9076473702282449567758) (lf 6510223393) (lf 6510223393))) (node (node (lf 13624254603) (lf 3211591) (lf 13624254603) (lf 13624254603)) (node (lf 11142328850567594852366) (lf 7822338316140471222316) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1044949476249747652) (lf 1130538758749208632) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1908841) (lf 8707754996888236507156) (lf 1908841) (lf 1908841))) (node (node (lf 99516339658901) (lf 3506559) (lf 99516339658901) (lf 99516339658901)) (node (lf 30239992635415) (lf 138553498501216) (lf 30239992635415) (lf 30239992635415)) (node (lf 15034097864) (lf 5534662808028219293704) (lf 15034097864) (lf 15034097864)) (node (lf 1990771) (lf 1098968476816801824) (lf 1990771) (lf 1990771))) (node (node (lf 3825410069) (lf 138550545711156) (lf 3825410069) (lf 3825410069)) (node (lf 1466539) (lf 891797947900542990) (lf 1466539) (lf 1466539)) (node (lf 1549285556453179416) (lf 9076626821371245559816) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 139104664527069) (lf 7305793448880598712356) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 13221568645) (lf 3440925) (lf 9076843027138708570180) (lf 13221568645)) (node (lf 1035927981531652230) (lf 7527091322972686172188) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1026937276964864197) (lf 882795697320525860) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1925349) (lf 7305658328797149446158) (lf 1925349) (lf 1925349))) (node (node (lf 112711552835717) (lf 3211609) (lf 112711552835717) (lf 112711552835717)) (node (lf 12953444525) (lf 116560312827956) (lf 12953444525) (lf 12953444525)) (node (lf 100344827939109294114947140) (lf 1153059506470518852) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9224444023324234301610) (lf 1062931982679539734) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 30238650343447) (lf 86871887822876) (lf 30238650343447) (lf 30238650343447)) (node (lf 135801968418967) (lf 882790748243132424) (lf 135801968418967) (lf 135801968418967)) (node (lf 7852433429) (lf 6124994647185017716744) (lf 7852433429) (lf 7852433429)) (node (lf 134706483601589) (lf 1107986671322202144) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 253979) (lf 123158724870216) (lf 253979) (lf 253979)) (node (lf 8389107757) (lf 828747553519894548) (lf 8389107757) (lf 8389107757)) (node (lf 1826971) (lf 9076734907762302648328) (lf 1826971) (lf 1826971)) (node (lf 140204310388959) (lf 9445669804630327558180) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 2617434119) (lf 3309863) (lf 8707908152260916215888) (lf 2617434119)) (node (lf 11611234443) (lf 123155772080156) (lf 11611234443) (lf 11611234443)) (node (lf 126458200121478) (lf 1130504672680280102) (lf 126458200121478) (lf 126458200121478)) (node (lf 16443580645) (lf 9445669792535699652622) (lf 16443580645) (lf 16443580645))) (node (node (lf 95667109314694) (lf 3162467) (lf 95667109314694) (lf 95667109314694)) (node (lf 64324987412501) (lf 116561118134336) (lf 64324987412501) (lf 64324987412501)) (node (lf 121509793800333) (lf 1071971070926241872) (lf 121509793800333) (lf 121509793800333)) (node (lf 1135037413930598572) (lf 7305739397988488773654) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 118208171548823) (lf 98966650126366) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737953558553) (lf 1153006725885853704) (lf 35737953558553) (lf 35737953558553)) (node (lf 6376054807) (lf 1044909887320227848) (lf 6376054807) (lf 6376054807)) (node (lf 13798732086116386258998) (lf 1044949469739221024) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 990895282651873420) (lf 139654889193596) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592287) (lf 85222217744406) (lf 4362592287) (lf 4362592287)) (node (lf 6241755165) (lf 1107962482066194444) (lf 6241755165) (lf 6241755165)) (node (lf 70926889394241) (lf 9002839861568947552294) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 4899151881) (lf 3506491) (lf 9445840982098098176110) (lf 4899151881)) (node (lf 15906218155) (lf 7896161313535881281566) (lf 15906218155) (lf 15906218155)) (node (lf 4899512329) (lf 1130538757541249062) (lf 4899512329) (lf 4899512329)) (node (lf 7449927751) (lf 7305649324896429572116) (lf 7449927751) (lf 7449927751))) (node (node (lf 29139004497941) (lf 3342711) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973625493) (lf 116561923440716) (lf 101716973625493) (lf 101716973625493)) (node (lf 12322920481182422974478) (lf 1130534364192292972) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 139654017663150) (lf 8781695096670051434518) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 7896026205551422750854) (lf 139649520484396) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516157) (lf 1062934733606715404) (lf 516157) (lf 516157)) (node (lf 1108003719927611542) (lf 6789149491433807593480) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1024123) (lf 7231871364596804927524) (lf 1024123) (lf 1024123))) (node (node (lf 35736342749213) (lf 95667712540696) (lf 35736342749213) (lf 35736342749213)) (node (lf 17114325167) (lf 1071941933532561430) (lf 17114325167) (lf 17114325167)) (node (lf 6510338079) (lf 8560172032700990390284) (lf 6510338079) (lf 6510338079)) (node (lf 3260675) (lf 9076870032243798425638) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 872488965) (lf 3293453) (lf 9076870042139403075640) (lf 872488965)) (node (lf 1026919682631049348) (lf 123155503644696) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 11953868503918762827780) (lf 138004547862560) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 141302345474257) (lf 1071934784021987342) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 7453250302387237781643) (lf 3342663) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040452267) (lf 138550008840236) (lf 16040452267) (lf 16040452267)) (node (lf 1044949476249731208) (lf 1130512371275055172) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 128108541542600) (lf 9003056024455457079316) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 117110136316053) (lf 94568200896536) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104730989123407855638) (lf 1130480481410842632) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5704933395) (lf 8707502788712033533960) (lf 5704933395) (lf 5704933395)) (node (lf 16443662547) (lf 882796790993436704) (lf 16443662547) (lf 16443662547))) (node (node (lf 3825410057) (lf 117659958689846) (lf 3825410057) (lf 3825410057)) (node (lf 2056363) (lf 1044920335231418382) (lf 2056363) (lf 2056363)) (node (lf 761931) (lf 8560172030501967134728) (lf 761931) (lf 761931)) (node (lf 9445872513900345000124) (lf 7674737337554715590692) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11074183301) (lf 3359007) (lf 8560226107782356140102) (lf 11074183301)) (node (lf 3825524745) (lf 105563585773596) (lf 3825524745) (lf 3825524745)) (node (lf 1026937276964839556) (lf 936838892849070116) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1990891) (lf 7674674275065304383502) (lf 1990891) (lf 1990891))) (node (node (lf 918828891447050372) (lf 3342681) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1573038) (lf 139650057355316) (lf 1573038) (lf 1573038)) (node (lf 100344827939109294114897932) (lf 1062958374113345606) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8389501005) (lf 1153003976569126934) (lf 8389501005) (lf 8389501005))) (node (node (lf 47832447049751) (lf 100066027552796) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968320663) (lf 936833943771676680) (lf 135801968320663) (lf 135801968320663)) (node (lf 134705007206597) (lf 7674521149379438624776) (lf 134705007206597) (lf 134705007206597)) (node (lf 134705544077493) (lf 1044942872669356064) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1269899) (lf 117661435084876) (lf 1269899) (lf 1269899)) (node (lf 12953559197) (lf 1130512368053829652) (lf 12953559197) (lf 12953559197)) (node (lf 2056395) (lf 9003056017858387312648) (lf 2056395) (lf 2056395)) (node (lf 9445881521099733975230) (lf 9076843009546522525732) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 10134560903) (lf 3359023) (lf 9003074071839315427408) (lf 10134560903)) (node (lf 15771984011) (lf 94568603549726) (lf 15771984011) (lf 15771984011)) (node (lf 57729259987013) (lf 1130512369261789222) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676933) (lf 675621310113693716) (lf 15906676933) (lf 15906676933))) (node (node (lf 1204243) (lf 3375473) (lf 1204243) (lf 1204243)) (node (lf 64324987297813) (lf 138551351017536) (lf 64324987297813) (lf 64324987297813)) (node (lf 8707800064226900869260) (lf 1153059507275825232) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1135037413527748780) (lf 9076626829067826954262) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 100615985488019) (lf 112160789856286) (lf 100615985488019) (lf 100615985488019)) (node (lf 3825639449) (lf 698140415009931276) (lf 3825639449) (lf 3825639449)) (node (lf 65426781003847) (lf 1107960283042938888) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204310421687) (lf 1153035862406725664) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 86441664234464075638292494) (lf 6346391613663047041048) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 8523341879) (lf 828747553654112278) (lf 8523341879) (lf 8523341879)) (node (lf 16980386013) (lf 8560027917512914272268) (lf 16980386013) (lf 16980386013)) (node (lf 141304358772929) (lf 8560172046994641551398) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 83572078723204) (lf 3408193) (lf 83572078723204) (lf 83572078723204)) (node (lf 11611185293) (lf 138549069316126) (lf 11611185293) (lf 11611185293)) (node (lf 57729796874249) (lf 1130511270958104632) (lf 57729796874249) (lf 57729796874249)) (node (lf 6912794663) (lf 8781388850795878055956) (lf 6912794663) (lf 6912794663))) (node (node (lf 46732801187861) (lf 3375485) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702859460757) (lf 117661435084876) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510223437) (lf 1130538762238869612) (lf 6510223437) (lf 6510223437)) (node (lf 8657952877) (lf 9076870023447705403414) (lf 8657952877) (lf 8657952877))) (node (node (lf 1677910037) (lf 112161863598126) (lf 1677910037) (lf 1677910037)) (node (lf 516139) (lf 1107970729880502284) (lf 516139) (lf 516139)) (node (lf 5839167561) (lf 8560036922513145774088) (lf 5839167561) (lf 5839167561)) (node (lf 2056435) (lf 8707610890496253411364) (lf 2056435) (lf 2056435))) (node (node (lf 53330676293663) (lf 100065759117336) (lf 53330676293663) (lf 53330676293663)) (node (lf 11806208975238779568160) (lf 1107970730551590934) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1040479) (lf 8781587004781436207116) (lf 1040479) (lf 1040479)) (node (lf 3350935) (lf 8707746009480191049784) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155655) (lf 3547567) (lf 8781541992974418231352) (lf 155655)) (node (lf 10625756950164884652056) (lf 109961363914776) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 11806492703664571351072) (lf 91269867290656) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 15101321375) (lf 9076861010750892507148) (lf 15101321375) (lf 15101321375))) (node (node (lf 109961364447364) (lf 3178821) (lf 109961364447364) (lf 109961364447364)) (node (lf 103915460010125) (lf 98967589650476) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107132035271) (lf 1044936279022436408) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577847527) (lf 8560117993903508357140) (lf 16577847527) (lf 16577847527))) (node (node (lf 86321931657363) (lf 3506557) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002839869819446395028) (lf 9298122900026426048596) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5436448841) (lf 1130538762373087342) (lf 5436448841) (lf 5436448841)) (node (lf 8657936489) (lf 828752495148040224) (lf 8657936489) (lf 8657936489))) (node (node (lf 1677910025) (lf 139649654702126) (lf 1677910025) (lf 1677910025)) (node (lf 1548459) (lf 1130485979371716622) (lf 1548459) (lf 1548459)) (node (lf 6510256201) (lf 7231952413996934955016) (lf 6510256201) (lf 6510256201)) (node (lf 114852675792889672658419772) (lf 7305739405685070168100) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 4630618117) (lf 3326229) (lf 9002902928456405270596) (lf 4630618117)) (node (lf 10847144912193109417990) (lf 6641602571436743295004) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125907840344261) (lf 138005219033120) (lf 125907840344261) (lf 125907840344261)) (node (lf 140752589668560) (lf 7231862345302922264590) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 9887797121270128132100) (lf 3408207) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16040583343) (lf 8264961099116549947444) (lf 16040583343) (lf 16040583343)) (node (lf 15772246155) (lf 1130533261996294212) (lf 15772246155) (lf 15772246155)) (node (lf 7449976939) (lf 9445840932620074926100) (lf 7449976939) (lf 7449976939))) (node (node (lf 6641530511650192507012) (lf 109961363914776) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105015777091735) (lf 85221278220296) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430134419) (lf 7305577260705321746440) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056519836713138) (lf 1107976775717404704) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 828746454143238280) (lf 112163071557696) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362575917) (lf 1098963530759962638) (lf 4362575917) (lf 4362575917)) (node (lf 1810643) (lf 7674737322161552801800) (lf 1810643) (lf 1810643)) (node (lf 115457138711704186634747998) (lf 9076689887159191650340) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 1006706695) (lf 3522847) (lf 8781695123058330501190) (lf 1006706695)) (node (lf 7046733833) (lf 112160655638556) (lf 7046733833) (lf 7046733833)) (node (lf 118210990497927) (lf 1062939682415673380) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047258181) (lf 8781532962685419290638) (lf 7047258181) (lf 7047258181))) (node (node (lf 2080497671) (lf 3539291) (lf 2080497671) (lf 2080497671)) (node (lf 12148170899) (lf 116560447045686) (lf 12148170899) (lf 12148170899)) (node (lf 112713566560397) (lf 1107994370387132486) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127639725) (lf 8560027923010472411158) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 84023517546408279848181766) (lf 117658213859356) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9076653869361651826838) (lf 1130533257969762312) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098999269653364884) (lf 9445408580458776805384) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9298262528114529304756) (lf 936857579513495584) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 85837127663781805736280076) (lf 1736788) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12684992669) (lf 1130533258775068692) (lf 12684992669) (lf 12684992669)) (node (lf 6510321741) (lf 9445795890026731372552) (lf 6510321741) (lf 6510321741)) (node (lf 70927023841377) (lf 9445840941416167948324) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 13355835527) (lf 3375413) (lf 9076861061328427384936) (lf 13355835527)) (node (lf 11068316684945203691532) (lf 7896026205547059920926) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 7047028807) (lf 1062940781927301158) (lf 7047028807) (lf 7047028807)) (node (lf 9003074085041038983332) (lf 891794094777696276) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 14161191059) (lf 3195253) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740197) (lf 9298113886230101524552) (lf 101716973740197) (lf 101716973740197)) (node (lf 7449747527) (lf 1099005862830047336) (lf 7449747527) (lf 7449747527)) (node (lf 8523735143) (lf 9445615753738217619478) (lf 8523735143) (lf 8523735143))) (node (node (lf 118209782210711) (lf 139648580960286) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115288703129) (lf 828747552983023628) (lf 106115288703129) (lf 106115288703129)) (node (lf 135804116164759) (lf 7305649318299359805448) (lf 135804116164759) (lf 135804116164759)) (node (lf 135805189939383) (lf 1108015258624950304) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 122606218043535) (lf 6715389545532692463640) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575599) (lf 1130512368188047382) (lf 12953575599) (lf 12953575599)) (node (lf 16980353229) (lf 9076545758776975998988) (lf 16980353229) (lf 16980353229)) (node (lf 1157564759124213952) (lf 8707908129171172032550) (lf 1157564759124213952) (lf 1157564759124213952))))) (node (node (node (node (lf 1138821) (lf 3227913) (lf 8707800052675719594040) (lf 1138821)) (node (lf 10773348927599370608644) (lf 9298077831044803428376) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 12953559225) (lf 107762541953056) (lf 12953559225) (lf 12953559225)) (node (lf 1843297) (lf 6789077437138304417806) (lf 1843297) (lf 1843297))) (node (node (lf 5033287691) (lf 3293509) (lf 5033287691) (lf 5033287691)) (node (lf 61026049777679) (lf 7527172396562072010796) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912455598217) (lf 1071957876786708536) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781927) (lf 8560172037099036901396) (lf 16577781927) (lf 16577781927))) (node (node (lf 117108525670547) (lf 3408255) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339772698647) (lf 9372081013107238862932) (lf 31339772698647) (lf 31339772698647)) (node (lf 123159329734856) (lf 1153059509825962102) (lf 123159329734856) (lf 123159329734856)) (node (lf 13577380159482921549904) (lf 1044925280483049504) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 2214797333) (lf 116560312827956) (lf 2214797333) (lf 2214797333)) (node (lf 1564843) (lf 828747553117241358) (lf 1564843) (lf 1564843)) (node (lf 1549291054145634376) (lf 8707691939896383438856) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 141304224719085) (lf 8781478931584518651940) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 9463472261) (lf 3326231) (lf 9445669822222513602628) (lf 9463472261)) (node (lf 126456052433063) (lf 9371729701549977747484) (lf 126456052433063) (lf 126456052433063)) (node (lf 125908377247941) (lf 1130494776941264932) (lf 125908377247941) (lf 125908377247941)) (node (lf 942183) (lf 8781388847497343172622) (lf 942183) (lf 942183))) (node (node (lf 112711552835723) (lf 3424599) (lf 112711552835723) (lf 112711552835723)) (node (lf 131403384971407) (lf 7822320306140008218676) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535388872717) (lf 1130537660042870852) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943819) (lf 891795194289324054) (lf 16040943819) (lf 16040943819))) (node (node (lf 7822230220957683957892) (lf 1245208) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802102669463) (lf 1130494775062216712) (lf 135802102669463) (lf 135802102669463)) (node (lf 5704933397) (lf 9445399573259522048008) (lf 5704933397) (lf 5704933397)) (node (lf 13724904574675183108148) (lf 1044936275599491104) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 101165338640520) (lf 139650862661696) (lf 101165338640520) (lf 101165338640520)) (node (lf 4094074909) (lf 738675560972320788) (lf 4094074909) (lf 4094074909)) (node (lf 1827027) (lf 9445624753240890982408) (lf 1827027) (lf 1827027)) (node (lf 141304358953199) (lf 8781587017975575740452) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1543626759) (lf 3309861) (lf 9076861042636729712710) (lf 1543626759)) (node (lf 3154468875) (lf 9298113862040845713436) (lf 3154468875) (lf 3154468875)) (node (lf 117661167575174) (lf 1153011674963247140) (lf 117661167575174) (lf 117661167575174)) (node (lf 7852564517) (lf 9076689875064563744782) (lf 7852564517) (lf 7852564517))) (node (node (lf 96217938911367) (lf 3490145) (lf 96217938911367) (lf 96217938911367)) (node (lf 1089971177462849682) (lf 139650191573046) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 114912724033677) (lf 1130531063778312272) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307497500845) (lf 7305658333195195957270) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 118207768879251) (lf 139648446742556) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825655861) (lf 1130537656016338952) (lf 3825655861) (lf 3825655861)) (node (lf 1761367) (lf 882780298318970888) (lf 1761367) (lf 1761367)) (node (lf 69826975031351) (lf 1098987168514752544) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 846763051944411276) (lf 1835104) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564735) (lf 1130537656821645332) (lf 1564735) (lf 1564735)) (node (lf 8389369941) (lf 6051171644292049518604) (lf 8389369941) (lf 8389369941)) (node (lf 70927023611969) (lf 8560118003799113007142) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 7305658333200028598407) (lf 3424567) (lf 9076870070726705397868) (lf 7305658333200028598407)) (node (lf 11068532865973856010252) (lf 8265060166213724373022) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57729796874309) (lf 1098969578946330662) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274567) (lf 1098959680723746836) (lf 7047274567) (lf 7047274567))) (node (node (lf 7748434236364146507923) (lf 3252619) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322573461) (lf 138551887888456) (lf 134702322573461) (lf 134702322573461)) (node (lf 7449665551) (lf 1153049058358591592) (lf 7449665551) (lf 7449665551)) (node (lf 139654017663206) (lf 9076734915458884042774) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 7896026205551489900690) (lf 112161729380396) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 101717040857240) (lf 1130517865075179532) (lf 101717040857240) (lf 101717040857240)) (node (lf 1108007568553951430) (lf 9002749773083725561864) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1112522164304265398) (lf 1153055653616320544) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 999903581552459918) (lf 9297933715856727310360) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819292319) (lf 1130531059885998102) (lf 12819292319) (lf 12819292319)) (node (lf 6510338135) (lf 8560117989505461846028) (lf 6510338135) (lf 6510338135)) (node (lf 3187075) (lf 9445777892120896274470) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204363) (lf 3195149) (lf 9445777902016500924472) (lf 1204363)) (node (lf 125356406571173) (lf 116558433779736) (lf 125356406571173) (lf 125356406571173)) (node (lf 1153027620231151800) (lf 127553751547936) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8657838113) (lf 738668406630514702) (lf 8657838113) (lf 8657838113))) (node (node (lf 11476787339) (lf 3227975) (lf 11476787339) (lf 11476787339)) (node (lf 11142328850567594819598) (lf 112161729380396) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 936859236700815496) (lf 1153022670079524920) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 860233) (lf 8781541973183208931348) (lf 860233) (lf 860233))) (node (node (lf 117108525703317) (lf 3539327) (lf 117108525703317) (lf 117108525703317)) (node (lf 34638307581975) (lf 139653010145376) (lf 34638307581975) (lf 34638307581975)) (node (lf 1728595) (lf 6051171642093026263048) (lf 1728595) (lf 1728595)) (node (lf 7986913395) (lf 1107975676205760544) (lf 7986913395) (lf 7986913395))) (node (node (lf 31338296188937) (lf 139650057355316) (lf 31338296188937) (lf 31338296188937)) (node (lf 1466523) (lf 1130512367651176462) (lf 1466523) (lf 1466523)) (node (lf 1549291054145536024) (lf 9445561702846107680776) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 139104664527037) (lf 7674728330355460833316) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 10000375941) (lf 3473693) (lf 9445777908613570691140) (lf 10000375941)) (node (lf 3825524773) (lf 7822239228152575868956) (lf 3825524773) (lf 3825524773)) (node (lf 954875284611965060) (lf 891802896575283236) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1990885) (lf 8560036925811680657422) (lf 1990885) (lf 1990885))) (node (node (lf 112711552966797) (lf 3227993) (lf 112711552966797) (lf 112711552966797)) (node (lf 12886327468) (lf 9371900851529957670964) (lf 12886327468) (lf 12886327468)) (node (lf 100344237589254090412032012) (lf 1130517868967493702) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941613) (lf 1071939182068498454) (lf 1941613) (lf 1941613))) (node (node (lf 47830836387863) (lf 94568469331996) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015642742935) (lf 1130511267736879112) (lf 105015642742935) (lf 105015642742935)) (node (lf 64327135043605) (lf 6789077433839769534472) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664461525) (lf 1153022668266995744) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1286299) (lf 1638472) (lf 1286299) (lf 1286299)) (node (lf 8389107741) (lf 1130504671472320532) (lf 8389107741) (lf 8389107741)) (node (lf 1728715) (lf 9445669789237164769288) (lf 1728715) (lf 1728715)) (node (lf 140204310388927) (lf 8707908128071660404772) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 4764917767) (lf 3391789) (lf 8781695128555888640080) (lf 4764917767)) (node (lf 15772000427) (lf 138548935098396) (lf 15772000427) (lf 15772000427)) (node (lf 1646665) (lf 882796796832153638) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 8707908115977032499214) (lf 15638241477) (lf 15638241477))) (node (node (lf 95668115988618) (lf 3195235) (lf 95668115988618) (lf 95668115988618)) (node (lf 31339638464533) (lf 117660629778496) (lf 31339638464533) (lf 31339638464533)) (node (lf 130305886822541) (lf 1130534362313244752) (lf 130305886822541) (lf 130305886822541)) (node (lf 1067481769849749676) (lf 7674674279463350894614) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 100615582834823) (lf 100066161770526) (lf 100615582834823) (lf 100615582834823)) (node (lf 3825655833) (lf 1153059502443986952) (lf 3825655833) (lf 3825655833)) (node (lf 7986667591) (lf 1062924286098145288) (lf 7986667591) (lf 7986667591)) (node (lf 13798700558169410289718) (lf 1062963868517138464) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 8117414155484147122316) (lf 7526974227183351070744) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8523358271) (lf 738675561106538518) (lf 8523358271) (lf 8523358271)) (node (lf 8389369885) (lf 7231862344203410636812) (lf 8389369885) (lf 8389369885)) (node (lf 8657838145) (lf 9445561719338782097446) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 9740205143286557491204) (lf 3522875) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 95119232770189) (lf 116558836432926) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259970569) (lf 1153012774474874918) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 7674584206371291693076) (lf 7449927719) (lf 7449927719))) (node (node (lf 46731190542357) (lf 3449251) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702591025317) (lf 9298113888429124780108) (lf 134702591025317) (lf 134702591025317)) (node (lf 12322920488879407054862) (lf 1099008061853302892) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 139654017630382) (lf 9076843001849941131286) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1253401) (lf 98967723868206) (lf 1253401) (lf 1253401)) (node (lf 499763) (lf 1130533258238197772) (lf 499763) (lf 499763)) (node (lf 1108007568553853078) (lf 7231871349203642138632) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1040507) (lf 7305658340891777351716) (lf 1040507) (lf 1040507))) (node (node (lf 53328528793629) (lf 9371729699350954491928) (lf 53328528793629) (lf 53328528793629)) (node (lf 17114325151) (lf 1130534358420930582) (lf 17114325151) (lf 17114325151)) (node (lf 778327) (lf 8560181039900245147660) (lf 778327) (lf 778327)) (node (lf 3293443) (lf 7305793459875714990136) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1409359877) (lf 3162383) (lf 9445840952411284226104) (lf 1409359877)) (node (lf 1368103) (lf 138548666662936) (lf 1368103) (lf 1368103)) (node (lf 11953940561512800755716) (lf 130852286480416) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1153045214564942032) (lf 1107963581577822222) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1155085) (lf 3391821) (lf 1155085) (lf 1155085)) (node (lf 12819226791) (lf 139649520484396) (lf 12819226791) (lf 12819226791)) (node (lf 1663051) (lf 1130517868833275972) (lf 1663051) (lf 1663051)) (node (lf 128108541542600) (lf 9076843000750429503508) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 99516339626117) (lf 95667712540696) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107957927) (lf 698136016694919176) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430150867) (lf 8781289765007005958152) (lf 14430150867) (lf 14430150867)) (node (lf 16443662515) (lf 891803990382395424) (lf 16443662515) (lf 16443662515))) (node (node (lf 84122774184073) (lf 1490998) (lf 84122774184073) (lf 84122774184073)) (node (lf 2056347) (lf 1130531059349127182) (lf 2056347) (lf 2056347)) (node (lf 778315) (lf 8707745983091911983112) (lf 778315) (lf 778315)) (node (lf 9445872513899808129212) (lf 8560181053094384680996) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13221666949) (lf 3408159) (lf 8781587036667273412678) (lf 13221666949)) (node (lf 7046897703) (lf 9298023790048298139676) (lf 7046897703) (lf 7046897703)) (node (lf 1630279) (lf 936838890701586468) (lf 1630279) (lf 1630279)) (node (lf 133056612319460) (lf 8560117990604973473806) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 918828892453707914) (lf 3359067) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1573036) (lf 105565330604086) (lf 1573036) (lf 1573036)) (node (lf 114912724082885) (lf 1130533262130511942) (lf 114912724082885) (lf 114912724082885)) (node (lf 8389500973) (lf 6125057705276382412822) (lf 8389500973) (lf 8389500973))) (node (node (lf 84022336846697872777953286) (lf 105563585773596) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7010591510958326464662) (lf 1130517864806744072) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510330671253) (lf 8559964864919107715080) (lf 121510330671253) (lf 121510330671253)) (node (lf 1135041812513980628) (lf 1062957271447273504) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 18143888187405) (lf 123158993305676) (lf 18143888187405) (lf 18143888187405)) (node (lf 16980123837) (lf 1130517865612050452) (lf 16980123837) (lf 16980123837)) (node (lf 1663131) (lf 9076842994153359736840) (lf 1663131) (lf 1663131)) (node (lf 9445881521099197104318) (lf 9445777891021384646692) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 11208302727) (lf 3408175) (lf 9076861048134287851600) (lf 11208302727)) (node (lf 1053937981860438154) (lf 9297933719155262193694) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 40136939708425) (lf 936839992360697894) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676901) (lf 6789077440436839301140) (lf 15906676901) (lf 15906676901))) (node (node (lf 1543675923) (lf 3408241) (lf 1543675923) (lf 1543675923)) (node (lf 93089501971846011145191444) (lf 139650862661696) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8707854109071898132620) (lf 1062977065811017832) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1957999) (lf 9445561710542689075222) (lf 1957999) (lf 1957999))) (node (node (lf 118208171532435) (lf 116558836432926) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362543129) (lf 85221546655756) (lf 4362543129) (lf 4362543129)) (node (lf 65426780905495) (lf 1152996279987732488) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805995245751) (lf 1071984262045827104) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 86441664369572614550798358) (lf 7526983234382605828120) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228243487) (lf 1130504671606538262) (lf 4228243487) (lf 4228243487)) (node (lf 15101304989) (lf 8781388846397831544844) (lf 15101304989) (lf 15101304989)) (node (lf 141304224555201) (lf 8707745999584586399782) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 900803497552822404) (lf 3473729) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 15906218149) (lf 139648580960286) (lf 15906218149) (lf 15906218149)) (node (lf 7047028745) (lf 891813891691561016) (lf 7047028745) (lf 7047028745)) (node (lf 16040927463) (lf 7305658332095684329492) (lf 16040927463) (lf 16040927463))) (node (node (lf 83418980732527781374738436) (lf 3391869) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 134702322458773) (lf 123158993305676) (lf 134702322458773) (lf 134702322458773)) (node (lf 663629) (lf 1153059509154873452) (lf 663629) (lf 663629)) (node (lf 7449976913) (lf 9076897045045469675542) (lf 7449976913) (lf 7449976913))) (node (node (lf 18143619768329) (lf 116559910174766) (lf 18143619768329) (lf 18143619768329)) (node (lf 417835) (lf 1130538755796418572) (lf 417835) (lf 417835)) (node (lf 5839167513) (lf 8707610875103090622472) (lf 5839167513) (lf 5839167513)) (node (lf 2056427) (lf 8781397866791225835556) (lf 2056427) (lf 2056427))) (node (node (lf 35736342732825) (lf 9297978751853001097240) (lf 35736342732825) (lf 35736342732825)) (node (lf 11806492703664705601592) (lf 1130538756467507222) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 778271) (lf 9445669791436188024844) (lf 778271) (lf 778271)) (node (lf 3416479) (lf 9002893914660080746552) (lf 3416479) (lf 3416479)))))))
set_option maxRecDepth 524288 in
private def p37786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe84906c723059d1dc638d87448edb1db431d8770a18f06e486385c0a403043c900520b8d1e08d2904c0d504aa024414546298bb2176c21e46278c52169431348778702221443b5207863a4816488886f91ee21ba901c6870f5e1daa900c5e5080947fe25485c0a3fb0cbc2b841d5836e07528fdc6070c4147e604880baa3ef06f40db80baa3eb148439351f3912a239e47d88e6a3e3024406951ef85d2049a8f6c255003147ae48d891903ee24b28f4c0950951479e02c844291d3236c47451e5858a0e828f1c30906e54786345863ea3bf23ec40651dd912623e440551db802a005c069509f8eea427a8ecc0350875475e31f877d0e4217028eac67f0d35474e87d820ea3a30f4c1ff51cf91f2224a8e6c5ad0b7e136a8e5c05d00fd47260c5817f032e397a8e3c91b03ea24923c2c7750f0947164958923027a246a3c3c77507621e1a38ec77d0e39470e17583a0a383191c237841e942b063c2998a14a37f09d41d0471d8e3a17028dec73b0f3946ee0718128896f12842e384b6a373055430581f0818318341fb87be817f02fc00780c0a1630fbc85851b78bc2109426d51b58ef618243b287bca36706d41ed813503bd46c60da83df019207828b5c3d322d546be39b87310c7d46b61da86c30f1546ae30c91a98806469e46788d1110107b60dc81ec8f3f1dec1f586050fba1ef434383bf0bba1e7c8d1c6a9026112f630291a2897312e42ce84bca34b174c35e909ea3471dec3ee91a187d61efa8cfc5e70f3d04c63bc879d0f3e1c6c32d863e825704ac0088130a33b002400284af0149466e01991998cc6021e17b821a810b021c0068084a32f01740425195807e10da8c9c5730ae246463468450a31f005c00a860b01a51fce00587f30fe1463635784a8a317025426180bca30b01ac8c251898c321eac8c3d09111950006000913ca30b15b488f518387ea1f02408c8b9102146061958232a2ff0fc4878517d890e1a8229ec5390a7a17028bdc685046545e63428230a2ef195434d5175859a0e828b9c5e109bd45c63418452a2df0b141a0516d807e04b28b5c3ab080545a60718170a2cf0e9c845c7cd21151f063bd87c0a2cb010400c51638a3e17028b0c52d0b29457e32e84d3086945762419146a2b71974269843ca1e7001c00090f2a2b323ec41147f98ff223aa8abcba5174617028aac665008210e28a9c8c9111d43ce08190f30b29454645a884d91f621328a7c54f0b29453638d876ea297183c2cb5149890e451e3418450a28b14cc502482781ca0e823fec8bd01fe1ff44135143803245060de809ca27f0a7c14c83a0a27b165487a84209173236c45c51298132034a41ed129107944ee4018842a15b005c0b548a9a15a22a289cc6a90ddd44de3bd82350d161a3c3e051358d221142899c68f046544c6074816aa25f038c0b5512d8a1a188241cc5df107144ae1e381d2914b17c42e584f30c322294894c90d1195449e090810f00314496085811b0031448e31e874083a717940e951218bc2151288fc68d08a944764578618a2371a4422a5119836e43fa88bc691046944562ed850d09b5444e445881991de206287ec1b721f9444648688a4a21f2234886c8db1049442e38d873ea213176c26d50f3a1e6208a883c7790f3d441647d8888a2071a44119510190662332401c8031151215e4808856915f42744664801900222ba876c1b721d943fe2f490fd877a075287dc88f1192213a87cc5e709c143de2ca90f5911243ce47d88b4a10b17a4842508d8c62423444350ed8bd643b2878c77b0f7543be0dc81bd01a543b61e581d4a1d71aa436a50e991ba1c42481c86b11ee240a873c6870ddd1a8e319876a8d431a8431986a2a1cb18ec31e86eea1c718cc31a86eea1c32014483490b8d0e1daa46ec90b121a237286fd0bf0d7e241438888e19006238285fc3b3217d437684888fca1b71ddc2fe86e10f4d43661a490d7872a0aca845c7770dc2422a86ac4a50b81434e3bc83c90da21e8285ac775216943460d482e9035d433e02d8081001e034a866c8090801432e43e8833920220ca864c80907fd431e07581ec90d3240443450c5816a084414550c381e21ca42a350c18d7e09b285fc5d70d7e1e2a85ec2c5211f094c1e083a091bf06cc2eb81c49013427443e47ff8eea0ed435f871111ba237c40487ff114a23fc3c5859b211d42ee1e18115080942e6064895aa16f07540e883c3025942d62eb8788a16704740d850b18372054c0f648d58cc210ea428c8f910a11bde84383748deb1bd431c86f681af035c00980d89107245c1ff8807900e220a432c80710c91fbe3f788d50c6142be43087aaa15b238c48950ab82ae06ba430c91311c62182854c50d136d429e1fa83e70fc52176486885ca14b038c00c50a3837207ba850c51f0a8d427e388878b11be427648088fea137016c06950958eee425284cc87b212f243441e50958bfe06d437083e30f560784849c915108b23444225091921a242a847c59d09ed423647c88d4a1170f5c2fe87ab2113100c843c90b121a21ea842c1b7016e20e61e381d4900b201441c508392e2028c4e050818a0a41fe2f8861883a706dc08b81d2880f18f431c81b903da05540a9876e880b06dc0e94375880e0dd4202507d8366172c1d48203038941ee0da85f507aa077a83cc4a309b141de1aa83d10809) (ReplayFast.packedGroup 6 0xfb418692c71f2e00bc09980570ab24b1473b89cd259e024400c918f01ce15c2967cf0d026630f471592cd83d2076c4b152cb83d2076c4f152c9805e0202963c6851513124454452c5805614cc06f8421028a4a16443925791f220a2315c62d0c56157c92b831311364a143ab52c385f20dca960c2f305d20e8295fc8890a6623ec45a8598a11b1a9c84652bd86460ca493d52ab851a076490a52a18e460e8292ec69b0d42195c24b462f911e4a1431751bf854245e226ac4d5098e170258bc5630b811d4e7d587530c824a949508fb3162e3de411e8f890096190431580711f3a4aac35084972502155c44d8893119223e442a880b116646fc92e84151e1a3ed40cc92bb8c2e165a95cc29b04ea025c12f52ab9f66012c320862d0c563eb43248fb10d3619fc94085571136224c46488f911e6202c3ab8fb300960c3418c92ab1d8a01dc00f8e7705f24abe0d0836e8ea3155c44d92850ea14a8632088ea962f190434282330d3e0c349508fb3255e3e248c08ec5162e3e5c32592931f592c5e2418b171f394abe34292aea5431a1411988ed065a3eb47c4864b25424ad47cb52b782b606ba959c04d25014ac63c787e2a55b0ccc19c83a08ea71d4c7d552a3830e01249564b17830e19e495147bb8a9e11523a9c7530ca64a943dd48f590f223d23ddc75311da3ecc329807118823e74026867925261a1433f8f791f5e08f47c486a1092e4a0444d8893119223e442a880b237e497420a84091e1a189c7da87bb0c2e1e9458b525d86d60dc40bb80770036007c92e8e7709ae047421e51bf861a089c14691bf06ca105478686271f6a066430b8a1ca37f0adc142925d256d235e47d88d70c611e5e36986d70f2e46fa942c8c911e523b632988eb8d021a6a3fcc7f9111d1dc647c88ec8ea74a143418fad256a3e5c01187711f664ac47bc804b047a3e243a9869b0caa3ec438b853124da223c44488c911f623ac406872f00ee0b440bb836e8ea73ecc33d830d0d3618d432a8fb10e2e49b444788c911b221544798631044e1d4c353828d0f461bc47d752b1a50a1dc47d992b51f2e1a0c7d6823304624abc18683ed1f12460418f8ec50ab64aca3b8d2b51f2e008c9588f79009608f47c48771111223ec40692b7a4e201da958c683256208ca95ac68309062a22959c1870092310461e802300ee203440588fb11f22224414926d083e10840a28fb1096614b429980dd1bb639dc01b82f9003204bc04981cb07414abe118819d054238ac02392af25114ac6196833d1f123b140ce8049254a4abe32b86551f2e3ec4956c023255349b43aac75500ed4a96341869aa50b3e747d692a11f124a947bc92850c7618cc33f86811f5e1a9c93892a8a55705dc7d98faf1f5a31041b78371081e10542048f0d1f6a1eec0c587a51cee0be47d8879b0f062c62954cfb30cfa01349408895112623ec47c88d7101618c403b87170046007c7d88f971cee150417c8744a50b49c402692ab254a3de433e92ad009a4aa44098879113a4a9c9428442a55b49c4186804d25463b1419792ab9f664a0444988f910164aa603b80231f2e195c34d52a3809a15642218893113223e446d880b105a4a8a953c6370d354a960268685230208cc762830d065a3ecc92b855f1126226447c88db101620b40c392a380ee00140a252a19f3a08f47bc927f8d0a49fc1185283a5063ed294fc6a90dad4a7685383a0a5370cb411952998d521bca8b4c1a122d14a5e33f86f2a52b1a14949c6530d35477e38d878f0e7d1dc6011842124da14cc3b88fb105f239da3acc833107d1d568ef88888c5f1d643178754a523008c936477180461084936852d1f6219543b8528f83b63c3293fd27f251b0a84945cfaf09de38aa944c6850d354a1e3429180a50b153c3b752838c2e3c32940c6790aae110a93fc2a322f149f61fb860d03d949ee1408273074149e68828894a4ef1db43b78687097949d60bb81a51cee156406f925aa4e716c426c527183323c32937c63d0e7d49b63268531084149ae3c983a0a4d31dac375863e8aef1b844e945758aea16bc2bb526780da44d2932c51f0ae5498e38d86610c7d49862998420a4b3495c92c8144a4bf05fc786525d804200746ed525b8886050492cd2471131495e33c855f08850d1e346806108a50d161a2838d068d49560179212a4a7013c0ed8140a4a3195434f524f8e7e0b243a1524d91de2082925c011001a05aa924c00d02d9491e46d882c8617019c228430786160e1418352458bb2490e3018620a48301b4881523f82aa182c2b9523d822e17942a34aad891a2a2632b869895072a2455683b515052a261d583a5074e2a2291dc02f00fa004c05e4173833a064c731416f82e600540b75239a47248ec78782431e5d48ee12382491e0d48e66aa8d4d048a352291bc039042948d64fc835f155548ce0718126a4631cac52647498bb218823a1c7490c6e1d0a36ec017015a42da36cc6dd0c6a1b62917c50d0bb6138a916c90510b7238c42d522b8c4218143f18626a453199410e48ff8a76170242fc29511fe240442f5227812202e2912c71b0e81488e38d86610e8148861948323074108d61f783f30469487e1f6833ea43b038c0b6521ba01a404437d900ea15f0a543bb90aea433038c09652178122035290ac09101a1484e04880bca4231dec3bc87e4a41f)) (q (ReplayFast.packedGroup 6 0x3eb244dc171002201f204ec09d1ef20cde7c4823f0c550cc623389b6813b3e743158f8908ce39dc3378d6900be027476280df0ab249642218fb311321a3c995409d9ad2017c7ce93050c56119c73b866f188230f478691331f66155c940889b1126232447c88f31166165495d852d0a6a14cc7da8fb11f2e198401a843d25160c3419b8331029a1d5c00c8715013a0af415c8413265b47b41d0409d894a08ac1518299054218fc04e84d70d694a2e6b4805f25163e72982cf890c564c14992c23f1ef14c1631584671cee19bc6b4805f260a3ecc34793251d8a156422188992657236c41692fb061a08ca992ce77260a3ecc6b4805f22654c1631584670aae4a0444988f9116616542998f971ad200d48c4c05f00f923d62f99188905f05143ab88f5105d4b8615092cd80fa003c06a4fad8df63eb2899c33d2265497e11a81e88fe71fcc44a4d698c5635a41248f8924be01349828f9ca51b4b840a2525f9ad218ac1248f8904823de492f806d26063b143488231054238ac9208325187a4b34786525f8c563e746b482411ef209247c4925f251a3b1292fcd6924be18ac7ce866f1ad211ac992854f0886226446d882d112623e440582411ef24cb40328e2b00ee0014995532d8c563e743378d6908d64c942a784431132236c41682411ef24cb40028145061a4a2a996cf9d0c5619bc6b4846b264a153c9908442a657494c78653258c5635a47ce82411ef209247c4928d26494a2e945822ca64b18ac6b48f9d08d619bc1208f791d8a4c940328e2b030e156422188931e1a23e40ed880b24b6001403b5329865a4c9e347822ea64b3b143158d691f3a11ac1208f7904923e2434a929b1f66157c24d8aeaa64708cc118831f227d1b762f486dca643224c47c880b00ed4c7e20a87e8a63b191c930531b8aae2baa98cc68f065a453298bc0eb0a554c5614282bea6270a8490b531180da446a47fc0e70b8114fe29f88fe88a71a44229530f9f5a4ae635692b8a61b0f141d0528d865601a48c0822d0d164a32985c7af0ed1482e034833d24154a2e15082a32515477e32d91dea6131564221530780d6113a982c04b00923de4762930386564902980c0950b814bfe0338454a5371a3c94d52fd8d56170297dc0df02fa051297cc1a525d12c5e2b48b16a5ef01ac2b68452a5eb17842a352a38d063eae03084508c5718ac22b86a11f5549c632685370e5d207e47c881e912f00d40404871921a21c41c0462b9f5618ac44b80611ad201ac762868325461a6a44bc62b008a3eac61e8f9d25ee225c02e805f00b63b147bc8e2b0cfa49c42ac84431132236c4168f0d03b6060c0a3830d06e210240f489e29043060c410528f81be05f4299802b020549c69479274a4bb064c29a8594912f3eac3158d6924e2225c49748bd8e361da244bc1771f3a4bd47bc867d1ad24bdc022925d00c605640ab81a11c563c3473b801f00ee204c43c889d117a4a0427784431f663ebc44b876d1f621ebc29a8fb50c2e166292ec1771f3a4bd47bc867d25ee011476285590886226c44988c911f221544598f0d24ba3ecc18c92bb044e3ed4146841505794976340925ca5ef4bdc97c8f8900ba3b140c4892ea5f301e44db52f79f1235a497a823d1ef14bd6342925ca5e718f437952598abe0c4c92c52f18c9a4bbe29b8420a5db1e0c57752a38cae19547cb92a31f614bae88792daa5d300c403f52e7912623e445985948ea7076c53c462b8ea635a47d5862b11771a0c24584508a9b067c04145498a92169c2a6462d8a6600ac2ca88b5117623ec464888911e610843168756a5cb16942b752e381be14cc0a2859525c320bc43c88bca31f076c715462b8ea635a43158177136301f401888239cee063c78647f183063c32315cfab0ea635a431589b109223e5c3f881a3125d1fc63a98d691f3a3b1402b8559231e19f4221889511f622243f8882325be01f400d8031005e39dc6ed80df0a66002c07f80a108394b7e2ac80570886224c47c88b3112a23ec41181a524ea39dc78680df005614cc07f81f70b21463e7ce8ec50ab2015c7d587531ad23de48c7868504660694186832d1cee3ecc06f9258a5bb19548ea52db804e037c29981bf01fd463e7ce8ec50ab23eac7bc868504660cb42ba8a18912f153c2ab8fb30d024532410c0530ab2076c221925b112e00244778821019526c661e8081006a00c40178f971cee376c7868533037e26c496c89408c573e24315819b1e1918ae7c48f9d231e19049448f7900b21a6c3408fb30622155c3158ec5139a267c0ad892ea4ff493444b518f987a463c6ed927f1d8a26dc2488f97125e067c73b8f0d037e14cc4a589c725b317940e852d78c6a1bca96ac65511d54b462db92c78b6215ba93fd18f1bb63e247ce813300ae49fc7bc867d061e26dc2488f970ab2009c221889511f622249368fb10caa1a6c34083450aea2b2293fd27f1f39463e7c48f9d005e463c7bc80590cfa020403e84911f2e4b1c762819f1cee00ac2998421111e221c46488f910aa224c22192810a9e3ecc34092d125a74a9c3b752d18cfa01646208c3d061a0cec19a822724f60a3415c52c78cfa016418785590886226c44c88c911b63c3442a882d044e051c14681d903b64854715518f9f3a00bc3428233231e3b1419e8fb30aae01f40ad89cca31f3e7434282310466) (q (ReplayFast.packedGroup 6 0x2344467487991a2228a3fdc8790ff5204e43c88128fef23243fb481d91922072450c8e3114121ae47b886a8feb24043fa438192020e0244fc901113d22fe48688be90db243443648c391b623c2425c8ef1095205e47d88168fdb23e43f6463191b218c22d1c8c70b45230646185a2917f22fc2d14873918a168a3fac8c10b450e06439838080171fd400547ed8fda002a3fbc7f700151fee3fd800a9cef06dc96c4e2b8d1211326edc469256535a63be91f4988306e48dc4c3f8ef2467a61ec5ff236130ee3bd91a0936301a48c04839836e20e2077c1bb01dd1c9e3be87268f731dec3dc47bd8ef61ef23dfc77b0f7d226e0fe907a839f06dc0e741d1836e07420ebc1b703ad1ad63bf86b48f3b1de43ce479b8ef21e6a3ccc7790f3107ae0dc81ea83e306e40f841e9837207a23d0c7790f41223e1db90b4911301a489948758d1a4bda414c069250d209603291be8fe30fc48da40c18ef603023ddc06d222d18b62f390d28aa7014c02c8e22813b0e541c78340811b06fc4a54001811a3e7404e80591ef235a4000805d0aa6014c9708e2a8c570a8406a45558a3e15ba2a9c08d1f3a027402c8f7900a638ac6b4800100ba0a8406cc0d902a608b218bc14b003102360008d69011a05dc02e89b0811b02346b4800100ba44d40468d69000218ac18b8f890346154c7cb8473140d154e6b4800103464c2a18bd3250c550c560d19196811b35a4046800103df017401881c3833e01f2046cd69011a3de4348862b090a3e5c22b800100ba39dc29990ff111223ec45a87ba811b070c6b480310002023498241c39ad200040e184851f2e115c8c28fb30c5619c473b862d0a9e18ac11f8f89011a07bc00041c3861a070c9208f78838702340e18e771ad24cbc00041c3861a000422b8d69090a3e5c315808d00ba14cc87f888911f622d42ca854f1135023631580011ad2068c99540019ad202347628001009e38ac02b8f9d0d22070602f82a1046100068c78ec50fe218ac76281c1009e38ac0468d6900be015c7ce86910462310461e9241063e0c9415583a1061a20b47d9855b062a114422b848503863e5c73b864700020bcc296812b077a0dca18ac08d1ad23b140e080571f3a4904186805f0d2220b47d9855b034a39dc22881c38c5619b46b48457090a18b47cb41c19d8a1fc47868ec51ad2023404e805f0d2208c40e081c31c5630f40ed925f13c5070e150808c838302346b4809d24820c3402f8691105a3ecc762855b0c56069473b92cf1f2e03fe2428450811b3b143f88d691d8a3de493a80ff1cee00c40468055013a018403e4141a4da43d42cc40ff80aa02746b4808d00c235a403e92151e1902363158055013a35a48c884851f2e115c0308671187e30ec0d28e771e1a037c29990ff0056223c443888d119223e446d88550fda20a4412800b25b603fc0448ddb038607040468e2b02820c5418c911f1f650c5602a8227255604fa0a0c54f02820764069408f80c21152046c05503b6494c047808d027e15542a98315062e168c1c08875118946466b49191034a39dc786921500aa02740308080a42b35a401a802f242a3e5c9758ddaa42b35a4315801b006a3e5c239931ca32335a402a809d00c2485418c91911f65485602a809d242a35a4030862b25f2020c73b80351f2e4b3e3238473258949d67628f7900aa463a90ad2151ad1463e3158f89231e4c9290ac54f0ab60d1c7d9518f813a35a4348806104620a8414f92cf1d891eee3dd8594a1ff00ac98e4fb580c2208e3448450813b02744118fb51d8a02746b4803102ee4c127dac7f1013907be6b4805d00fa00bc008862b188230f40b8816d064e0c840f790bd082a103c7da83a10e0e4c3a85ec8f306e507be7868e771bb606fc61e81ef0b4a07444a548f3857a423c15f489387da42f243ac8d110e920b602f929a866f1ebc3b6409d813a18ac6b48337034a3e249928d6900be18ac7ce866f08ce027419b819f1d8a1564221889911b620b478688930d1e08cc118830d0542463c0a348939ad2017c3158f9d08ce027419b819f1d8a15643378443112623e445985950a5a165c44c88db105a3c340d28f8900621a5461e8fb30aea0c4c0a381d903b607dc71582a104620af490a8081128e18cc87f843d09290cde3158f9d08ce35a404e80310cde310461e88f3066e4cc4762855908862864449857511f222cc2ca852d00fa005402d812d24ea0ba41b882bf057a0ca484753319ad24cbe0189304a65708fc7c452e58b4e15ba479cd691ef2017c479809ca5bf169c97252cb80be020a941c4a509bd49d67158ec5187a10249658f0c9f630c7c1d048f3806201f204ec62b1f3a119c4798f79013a39dc3378d692506068c7628f0d25be156493a8f970886224c44c88f911b622cc41685950b2e4bec296853503fa0c647d88fb30cc21c6c3a2836713594a0e3158f9d08ce027473b866f0d2a281c24a932b1d8a15642218893113223e446d88b3105a165c97d830d06e21054941532b9ad24c2e01a930580ba01f295dc68726154a2e14682bca4b303244f14fad80ba226a479c09d1cee18ac7ce8d6900be4a6c7d984670aae4a04449889911f2236c459882d0b2a14b429a85331f623e5c3308fad11e53ebe2ba89cc9f5b0c3419592fb1d8923ce6b4805f0c5608cc31d868b1f5e1c047da873f0f1e) (ReplayFast.packedGroup 6 0x11642458e2908ae000470b87951c1a156400487fd08851e5600084591c2e18542488e27091638a422b805d0f2a236c6e78027095e207c0cd818f1c4a38248b48327243a430419790a31c6616942d8855709b62bea40fc05d1716207c29685331c1200c486080e30252282c36e8018903f166487a841c8f2b05dc0cf8e09005614cc2cc907b116a441442484208007116406e848b00062a247bb413f8ffa0022001ca8900050296299841c801318540c185968007116406e848b09223e5422b8001014a3c2c8da80031d92236a001cf0b00a205dc3ca81a5033e3e1c761830f1f46000c00484ff136900260ed88871116207c92b884b027e082400483fb2516032a001c1db0006001409f882b249a212c0658209051a0fec15e47959cea00ac2998599116a44149368421083a3e9432584ab1f420a1415f80bf0db20ef43ca8404814b116406e848b09223e5422b80011bb212bc0458f0b236a0294718803100fa3b2602e8ec89c63376404584af014a3c2c01380511f46067c76181db136a221c445881f1032032c053828d04c20ae24dac41f109319048ea40a59bb2009c73a91b90a660294889841c840f0fc41d040f3882a0afa06ec0f308b212541038e231c5a38a48fa855308b2115c0008e170c2a037470681830ab245c23fec8b91131037602e80011c2e185401a845908ae41ec11f8e250346236c6e780dd031e212470440dd81ba38cc940855713690376197868722d205c48a68e0901ba38c401281bf0a6a1ff26efd0e50ee5081e0798001255611640798495000247d46ef8207234138be2ee8798840f38bc22c8457000213a478591b5040e3b26761818303b639ee49691bd1235081e7d1803500ba236c103884981c648748b483ef214616c43068848916f1c247d048498dea0a748a1420789d2376404591b51e1646e473a818f004a3b2410388491096205c45b80a50b3212ac2588e7a9d9301440ec80c902da05bc06e830d10ab1fdc42a82269cf714b421e865d0cc239ec29a8fc09c5f014422c84570002068c0d284e91f463c2c8da8ec31cea076c7178fa7139938be06f81770d0e38bc2cc88b324ae04fc18683370e1a3ea2717c52d0a6a3e94330914d0e360d8c3a24ddf81e600048d080f3000213a4480c23f1f0d03ce000806101e63dfc71140f380c200040798e2d0e064b8471740f3a5b61164242806108ae00047cd890111b603cc7dc805109d6115434686891d923c4c7e28ddf0306076c18c855b23024a140a340f380c2236c079803122d2038c90e8327214616bc2d285b1003245041c381d5246646ec73ec2f90a8503ce03088db00a213ac7dc84550d1239f46ef802b110a022c443888b0fda20648ce80f30a0a4afa971c615031e4afa480c45900c2115c00081a3034a014427584550d1a1a2473e8ec91f8a0c642ad89008ffb1ff42cc4f9b88b212140308f9b00014afe95f8884a5c31a2422a52db80c200042758fb908aa1a2411f8f8ea5b317642a252cf87ee4b1630690a2a567176c26c4f7f89d611543448f7ea55713a47bb4fb989d611543448fb89f3713ac22a86891f35116622c8084a50f04440775181804e460293ac383069147d6338867d1f3d4706340869e951313a40004463877a101222cc6a11e1a2a240bb84590002118c70691c11c5945c622189b5913222e42cb44639e1a2a2422c800122e2118c0ed91f513693aa67548f0a9f130b1c0774a8980022a247c4526980be020245ec6811179497e16580eea4b717a40e852158a8a16dc26d51f5a37a256a8f7c5b10c41465e02f8f9c9f4f15642ad8fa6a2e313a47614f899f1201848b89196a38338a402b85590cde110c44c88b90b2e185470b51bf887210dc3308546a37b181c0f551b99bb23c2c0df8e749d53156475449b5936a13a48dac6151e1546c62a088d49e1b01842274a8980023c3454491ad08c238a28d6c06122e12a267868001112e0184544867f1f45469633f8a889f4713a47d14fb38c1a07c2786c0011f66018478651a189d23e7a8cfc4a52281436661b8c390b81002e923800a92830fb486c4459a33e017422c917121fe00c401789410001467e02e845922e243fc01a8f89000144ce3f688869283250489944598002017487f8035136e113c22c8f9f08de3e528cbc47908da3e628c8c095098e46328c7c6530d31460625791c0a267385c231c4e91e15116623184591f31445e32e8438a1ff017404050dfa1ca1da2869d0e525754306071921d02e242fe1f790b78c0e428a4a0d0b709d238244a08dcea16f376473a89418c2a06fc4da8941216b177c0e8507b89d2139c7174fa389d63e8a7d9c44f1e1a00027cec2a31f2f1a2c1184f8988da11847ca4f79a21a002a786c47908c23e7a3cbc65b0f2d3b160be92c4921b1a1c934490182fa4b8a06cc06301b123ee02b925a91f31dd48d248f7836e42da478c77521bd23be0c792da91c70ed486048db805e01f246cc05b00f9234633f869c919f03948f748c98eea46b2463c77923791e7e3cf84bc896f13f425b41c5836607120f0c1b503c11e363ba878c838f06cc0e341c9836607220f1c1b503c5077e0da81de83bb06d40ee47ad8eee1eb23d4c7770f511e9e3bb87a6918b1dd485f47898eea1e223c5c7750f151eae3bb87aa910b11cc87f4847910a211a41dc885107521ce46888729147)))) (q (q (ReplayFast.packedGroup 6 0x417c243869ca287120c21c51138012371400e910320ce20947f98239009608f47e1807720361964406821b220a0bdc83892b524da40e2881c067001237141208ff30542437e3488230850f00246e28cfd19f613bc72d828720ce090412482471fe6406c7e18065054208b4118831f064a18cc7e2c21b04320bc47b3c27107410a1e0048dc519fa33ec4128ff3047208f47e1901b0cb2086c10c827b04e20b9c1d082a508120af20e1d06f0012371467e8cfb050e3f0c12382390486419c7f9901b104a1a1472d8f670502070c9914f67801237141438fc304723fcc1239067104a396c121901b10523bec8378f6702fe076c7e2829f03d200246e282432036246c4a8820d12aa0d9c15f4fc5904a3f148bc50d3a09e13bc72d50c18012371483dc17f1ecd3f1672d81c380da070a143c0091b8a41ec80d82871fe609047e2507b801237141248fc5a0ce09f4785428799fa33ec143827d043248dc319863505ce4c8c89f8013045e097c19283a0850f0bc41434fb98cc6086a7d4c2c507da0d0a7d3c5a50ae53e8e31982189f4304748504f9b829e03ba7cbc05d0346020a785c65904313b262ec85451d8b16bc3104ec1a292417a143c2870429251e342865909c708cc118821b1126086206cc665043501460ed895c801301447f9919720de036472d80090385051601a848f0101002e3328218801301447f9919720de017c0048e07005e0204245848920ce1c0c82f400980a23fcc920830d00be002475180d91cb6022c01284e30912114c042854f02ee056c77d804f01be002c0a244e381b2396c82f80511fe6465c275906e80a3036472d84e320ce0144249848b128d107613e821880a3014402e8081062a00cc80d82371f85014627190671df610740048ea302fa037c02880d91cb619f42ac88fb03b63d9a271c05100123a8c338823f0476406c7e1919b006641c429a84e3209e26f477d8e7b82fa272e713855925cd1fce06f808b004a1fca4dec05d034601f2271c0610102121424484e28fe71fcc7134947a09e13a482f489780660852028c45700a2419c2338473209e40e4030889680a3115c06c8e5b00a2002475189472072116c299904f00c21a0c040869d006600bc32a8fc31c0e41c42a482dd011626cc77d8315060e263a4d9c02b01be3de4947494788ae036472d86571e262344030906f038713bc82740098062002477d805d038500267b381330062036472d81db0012417c4a3904f0aea15644d99067092649a40428ff3034a406c1a2830f14ce46f428a49b3928e413c2ac81330aea002482f80d91cb6076c0c184670cde389c47d88951132001488288b91366123c81c8647083e12ac8a58512928f002482f803100c2122404040098062036472d800920ce13a482788ef80c2122c040441da09e04fe03088ba801311e430a80d91cb613ec0ed8183026600c473d81a5203613a482780090a9e0184040848509c6446c7f9400980c211e406c8e5b03b6060c02780091166495c11f81471fe60c3488140d980b6107481c80351e26020403e906708ae123c2428f0b20be413c06c8ea3033e3d9c77d8559027e389a06cc05b083a40e478990671d82381c01a8081090a413c247905f01b23bec2ba85591ece03c430a81bf139642d44a340d980b6107481c8f1320ce00d403e81a3203608fc7f982a101b1107602d8f9708ae3b2480d8ec51fe63e6c03e81a503463d9c7518efb083a22544de888d221a23bc7038ec120ce122c827867d1c4d26f6764901b00b63e6c03e81a51d4614cc0158f9708ae221421090670ca226f47e1441d9d92406c02d8f9b00fa068c77d81a51d463d9c7cb8457220a456420e88ef1c0d3e6e7628ff31f2e016c00780331f8608ec833848b0926413c82f84e701aa0aa48374ec59d92406c7cb845700b620940e082a120ce1a441168647209e0c341958efb259a015c0d28ea30ab23b12764c05b19fa33ec7d08fc3006626f4833823f1fe607041508633045a086410d82c504f609c41d083ef01ad26f602d803300fa3e5c22b84190916124c32c904f20be086410d827d05a2381c26e84af1d923a8c0cf8efb0aea15644de4ec9804e05dc29980a51d9222327cbc05b0102006c0198031005e3f0c7518e070ca23e5c7cd901b1f43091411b9067104a3fca7cdc3151df63d9c29988ef221e10827cbc05b08e6419c236845b20be45248274f7f89561442764d10d1d920412789c0350922020220ec02b0a66107421084ab0ca2495413e8fc29e1719a433881c11fe53b260df8f669d830244017805b1d8201f47e1827d246e02f405c8ec3822a0f0c2f484049d83016c11d93131fe5138e82f9039047608fc7e1901b00663d9c9718ea3034a01f226ec4dd0b52138a719c7af21a5029601580a49c6327344e78e298af6271a415c2b11f2d14a6294872301dd000e001805f105638c488d8e289c63000c02f80011f3a41ea713c0572611389638b926d0eae230c44648498ab23b0213cc3a104f21ab44244e17858a0c02706c68f046138262c189cc9bb3096c31f4dcf8f221d0a57dc54108792a2631c86d2936b0d644c948498126097a415c0010006017c7ce8fa30006017c88d481f8d0e437a3cac5af0a89154e87191d488b319fc94940dd8ab23afa001c45901ba122c0018e231c52154c33e87948ffb14cc0be85948f2b) (q (ReplayFast.packedGroup 6 0x22fa9e2c76527892b962988ae4a7cb045c2a253e382b206ba9c9c6c109fe4e4a9f0c3f50f7d4f7e2ef90baa7bb04549ec53db8bba18143ec8624a7b30f2c20253d7879643b42688c3ea7ab421c3d453b787d61f749e5485d8bba4eda148c85d05214f4e29380eea7a30f9c15c53cf806202029e6c3bf0fbe4aaa478c7c511e14ebe30083e30e9e4eba9e5c3b906ce105a9e4c24d0d82028c13653c78dc64f0a9e2c15b06854f0e1f186010f554f063028622a77f0fac3ed8416a77b04540e753bb8a1243a29dcc65f04314cae0648295852a4cac27b539d87664ccc395883b12124e72837c65b20de1b5a9dbc7df220d4ed62e9878a81cf039c9d9c7210a554ec639191baa75f04f43d693ada126078a431c86305294eae034822c90b30eb4161834f041a0b7c42c826e90c7211443153a98bb24cd29d3c20d04d24e961bf82e0a7470ef420b53a18cc6197c3d0539f849a09b29cec6c30ba61e329cdc3cb220d4e66848938c9193174c46453978796074a42cc86b10b112ee25084baa7271f349c953958c0618929c9c3d70dc217f487453918c0a1f023fbc229243d18c63fb8630a71f0f5c3d4538d8bfa4da29c5c3b10e561e229c4c43f0add4e1e2ff83e326d14e161ac83fea70716c426f53818cba10ea9bfc3ff26fb20243c5537b8dc243a225ac4a109694dde2ef9376a6f318143ec8622a6ef20e420280370156041c00c49038762240c3c4486f90de21029bac66108714dce345822ea6e3177c202536f91ae22529b6c68702614dae29180eea6d31b843d553678bfe03240f153658cbe086a9b1c3bb0fb64d8687685eb050a441a9afc51f0ae10c6e110831aa6bb128427b535ba3de137a9acc11d06094d5e37190e8a6ab18dc98453538a22189a9a8c2f90e8543a687487aaa69f44ec27b4ddf8d0e377a9a6c60721614d2e1f187a9212607829a4c68d08994d1e2fe84a111514d1638e8744a6871ba43d5534181ea0712481c90305c522a63d588a909ed4cfe04f81c8a5e749dc34392f2a67b048c202487990f22452439c87312294cee2ef8462a6731d3c3d453378b5e150a99ac6030c454cce1d685cd014603f40e453318bb2188a997c685045d4cae43288aaa64b228441b531d8d1a3eaa989c905114212ea987c5470a864c3601f9116a617196c3a093098c7a1b4a97bc03d04294bbe099874b06854bae32c8216a5c7177c87e52db8bbe0752955c3e506ca105a945c3ed1f620aca942c5330b3222e4015888d24c149660cf921ca27b0654299802b2279247e92c891ea4ab1964926c033043146b624591ac839b00dc09781b7039a1702852c063214947d63a2873f058a4c328ddc0e5059d46e630287bca36b019c41151b18cb21a6a415c065105541be31e8744a0cf18ec9794ff3803e11d49304e5b807208626e2c87b080533f620683a08387121c72d40098012371467e8ff3038609048334fc38cca41ba0e1ccfd1fe600246e281c304723f0a0e1c1c30cb2475277dc03d1df5467630590a2a2e31c7c16744e38cca0104271514b807a198c17f821aa28700ec21b51038ad6115280dc665008210f27e2c09523191ac6358825e99fb070c151868b25ae070c151868b0462003411780091b8a33f467d910320ce0924123901b1f860c9418f8fc4a20747540e150d38c7a18d43a250c1881e0e8283dc2a1057141c607182f5025941be020843aa0bf01044a3504f807e46c2460c4bb1142230281cc65722853bee32c8ec185ea086a751c06d22b9396e03591469c0f194420f485189461ad2315c6830d39117e1628342850f1a0c2419250838741bc0048dc50386006c143906708ca117c703803b007200dc81c8fc31d4608e412186511fe6406c41288291cb63bec02390c100ee2034882926088d7196434f445f850e419c00d800d001e00246e2845f1fe608e411e8fc32036010401e90391d46117c7f9865908d6413c33b80091b8a012c0c984ef00ee396c406880b220a2144936907105ee035410b828d056a089c186836a88d718ac0048dc5009611ac03b462b8012064c6e2446b901a44148a4905f095e029222fc8251cb613bc760904e850f006c006800f0012371412082471fe63f0c020803d20723a8c143904f09de18ac72d42878c8e00246e28477048e3f0c124901b04823fcc67e8cfb22064c0c3488e5b1df64c8c023817b04f60bc403b8217101a198c88292ef20e1070e83780091b8a33f467d81c31c0e0a1c22f8fc308ca419c120824908d63fcc80d9171209d119622b86a088bf00246e28457048e08e48338ff30d0a117c827806d228d117e0048dc508ca117c82f8aad20710a1e0048dc5050e434c833914b1f8608e41218ff3203620a483d8efaa29700246e28cfd19f6196410d82190782452c77d91a11fe608f480d8271233946860348946a33b452c77d817719fa33ec17383a108120c9c1b8514b801237140c2817b20360bd475150d38012371467e8cfb048209241238ff320363f0c889806d00ca434a889d169264618cc10d821905ce09c489f83a1064a08b2143c0091b8a007467e8cfb050e413c8898e5b008e01dc40688172296419c1208249048e3fcc80d8fc322e301b4348932322d309ec1788214a29700246e2808b22963f0c11c8ff300da3b062758ec0a2971a0c0048dc5003a196410c8261014e12ac8a19039095e) (ReplayFast.packedGroup 6 0x2d14249848919be32f4337823b048a319c6458cf717e2389c44a910524c22f1401881a51cf933de0d19427137933ce89e8cbd009a306c6528ba1188e00b45ba84570b6a16ec8a48bf10ae2061c03b8b7500e244f460d8499197a32945d08c470ca200b422b83890b5a20344059105239e4a442108ddb1c4e33dc2968cfb0cea195438d88bd19e61cfc3d79106a2932dd4038913d183612645d08c470472090c6338829191544f6a2b8ba1983632945ba8457043e334489e800d003600cc01e8b45178a452465e848719be064c44288911026090403b8c67008e437c1508ba0a29344f40198b45009a00f45e2801b16ea115c0c98077227a2dd4019843f1836126432c8b4523ee202a89ed43322962dd422b913d19be087c6688487197a124c5a2804d178a064c60d8ca50a6619649739148a867087c6688b75227a337c2498b45090e32f460d8ca50cb2115c67b9291110e47de8e78ddb229323ac67d513d98362dd40dd85ad0b7606f48a48b45227a150c8fb943300f200628fbc21f19a22dd48a48b45183632942448cbd0cde191c22b81bb037a2f140159261110e473c7138bf100ba006289ecb75043e33448a48b45091232f460d8ca50c8e115c8cd8c8b22962f1489e823f0aae15646338cfb11122fc28a4c695229232f4a3a946ca293306c038869516ea10fc24c4c1b843e3344a44821f19a22dd42408cbd091e2d14026848d19be19bc22b81bb037a306c623916522922f14a36806500d22e843f98bf0a293306c62386650082087c6688b75091e2d142468cdf0492086c17a8c8a9837087c6688b75091e2d14246947c96eb45244db8b751742019c02d948296eb26dc8a48b7517e20174035948296eb521c5a28133290a319ca388ca5043e33440db8391072e06e48fb808516ea306c0ed8935037e2f140d28c8b067e522e1878956a91347dc5ba5487a90a04cc8a480c300e201bca388ca5256a51b2a42c9b7229201b402f9483997a11a45a25471936e51c423a8b44a8e34524030845b197945268a48cdf28e23294a40c473136d51c60dd81bd003206f40dd9165188e452466f8035048e2d1223bc477136d47de01d84cf23ed452610f8cd128e22d148a48cbd28ff11a44db547985660ae2a38c5bf0b5a4b2478984e10a21087e10f9471174151d60dd81bd00da0062a39c48311a151ae01780baa8af311c11c82470486319c66f94571915087ea358c47043e2dd427d85bf0b5a06f40dc947500ce51cc06884d9054247dc633802f28f151d60dc947528f70aa406b5475997a139c6795473843e2dd401d81bb037a019c00c546b843e2dd401c81b7037a09f405c421fa8e22e84a3a821f289a319a10fd46b168a012c10f947b28e22e8411e946d19161964a3f8067197a139ca39547fa8f63bec5e2865928d62d1400e81bb037a459465284af183606fc0c58077101a441440b92f1015233dc1309420a8f751ac5a28c4728f651f61238cdea89b0a84a26547ba8e22e84a3d882518cd51ee623946b28f308e45a25475a8d611ec5a2546ba8e251ac5d05443837606f4a215471837606f4a3a8b4528f2319c27584e919e632f4344806108a2122c66f8019006651c2559c2dd0a6e2acaa2bc8290d0a16d42dd806d28ad51d6a3a9479a8f20a8ca2f84e9197951d6a3a8c66a8f313ac6794087810e086ca3bc2f50a8d51d6a368239188e19642759473a3aa33caa38c23b188d51be30081e0a8db319c1208cdea89b06f40dc806501b5511e0db81b9289a06dc0dc9446a8d7016c8775469939e274c3e789aca8cf175c1db878aa8cb42642005463a85e018464d5461819224d2a2fc06d21bd21fe42d887ea8bb13ac2748cc0a8b716d42dd945980da1a44981945788aa515694d8572a8a7312c1238ce2a107420c4a55451973a091c5c5544f8b7e16d42d685bb1732455c2738b94a89b513449a81fd1291513610181f512c1512e2338b38a89307d44a541039ef2040aa23d3f51355326e64d8473288d326e64d84671941511e22d8cb8a85f197401a848f285d4a5e3549296a88b06ec0de80350031510e0198018a88332a45e48c8f25e250846804bc99896323c77d8bc8a87f47042b9543d82b606b2891d1230da950ee2348475193550e6010801d16c150de33f86eea86b00fc9195433837606dc01e81289cfb06ec0db85ad0b7604a473e8126a8631974a17c4cd087150b60dd81bd003150ae0df8c16a85350a40208035165150a659a80331869509e195924aa84b0f54200542392c607cc4a548c78bc60f1446352e78aae4b9c94044e38d2201b4271542185ee085aa0fc0a3038d50762c389b6a81713f42e380a3038e4c94a05541b8cba196c2a154198bca026404885c107160752a0bc5cb26815056876803727b1504e1018205123150460af81650031503e2f987770366172c3fa540d8a3e1512a05c5c70975502639987390c7d501e1f7860b02ce07b2a02c63b0c661d12a01c49d092e1a0c22a540187de054c0f453ff8c1605540f553fd900622c29fdc60b02aa07b29fcc3ef02c607a2880d1010c314fde05981d684df16dc2d8857284d709bc1bc826aa7eb24fc0fb8958a7e70f2c3ce53ad87c64eb29cdc5eb27354f662f593d8a7e3493c18053ef874e4e7a9f6cd6d1f6e09047be53dd8bd64f729f5c6090f794fa608b8e76a77b0f0c9de53e78a32))) (q (ReplayFast.packedGroup 6 0x26da522cc8700be51142398c7a942b017ca228c7b0b6a16b4522911b091251d43108c83006201ec30a8bb5281a2852522d197191e31fc53782a1148929be02f9197191e06f40dc80d1148b13bc5c7469da32e194c34288250d3a2e3c249848b28ba320a505c62f037a06e4505909b171d282e3178b4512fe321c62988fb073606ec0db8391037a030c522805d14160a145b38a6f0566323c1478939037e00640188bb494df194c2da85ad11a2124c94b8621056a511a505c39b0722282c15c4a4591f618bc5ee81db072e0e4419f80c31489299e14280b8948b18bc5a2897f190e314c1cd83910372255c11089531417116415942898cbe0a2410c48fb91f6282c94a8c06941718bc605823714892606621823718c525fe4bf8245047e30b24bfcc310476314a47dc62f1816305c1228a448c5f16d42dd862f0346260447d929b288a15cc94a8a0b08a6326c4db48fb8c5e068c2da85bb11f625fc329848b287e46b24bfc98111f6510c31781a507360e442d685bb14de15145338aa1091243bc4db882308e60acc6718c6317822e74147853312fd2a860dd81bd154226dc559c07b00312a862368473199929be4c0944494cf2fc462b48fb930243bc4c0862f11f61a84505c07b285923ee4c0862f034606940bb8a671416115c03d8a6f285e2e842df85b50b5a16ec5508bd71716310c86c8baf185a037c0ed85590ce223ea550c5bb0b5a15142da857119be2a846318bd918b62ec433780df03b6156447d4aa18372306c5e2823b17e22fb429981db0ab229d2537c1bb037a12548b28cd0941718bc0d185b50b7615c44c081bb037a282c4db8c9b285e45940018c1b08c232924c0c62f00f226044db4a67997a29165a28c04930318bc0d1807900b6017c0308981001a06942d685bb28c6326c66893812336151a505cc630662316a4c0c5b50b7615c41cd8391072e194c22c91c105660d244c08a0b171a316c2778c6a9417282c5ca8cc719820a3c18c855b1541282e1c885b50f8216fc2d685bb0372282c6828c1f22ae0c642af81db14cd282e2778ba90ab20c6455086e9159526065c28a4517c918be4c081bb03722d145af8a0b17ae01740b6816b065e236c2a7830d189a2d845598c4315fe000453786a916ba1a2423c89b7090a1bbc61a87a30c5e46025aec5b50b7615ba57fc5b50b760214244856e94df312c62187030001282e505898100b6017c030805d170a2f645f2823b17da1164522c4ef17e9282e5af89810b6a16ec5598b5d16ea2eb4197856f13022d7c5598b5d16ea2eb419588db168a2bfc042823b16e216fc0db85b50b5a06e4244848509b618846528bf1095e18545228a6f03e6282a57fc5bf0b6a16b45b180850912121426d8c5f0c42315c257861515fd2eb62da85bb17da08eca2a8bd896eb06ec2da85bb037205ac5f6823b17b24a6c920857896bb06ec0dc816d17da08ec5ec919717ea446c5f28b75045a0a845ae4b75a32e2fd45f28b7503822d725bacbe517ea06f40dc822b01a22d762778b84956706ec1c883970372194c4758ab302da1a6c5ae868506912d7646d8b5d0b7e16d42d686a106e2124c248841509b62fa45f08621180212bc30b89be96bf2d144c081bb03722f5402e816d02d60cbc1958c05156632f25a2c03317412ace35085b50b76122c2b749819302006c01a8033005e00c45ba86350c722acc13086c90d8e311c5af8c05181e19445a28c15095e2eb4107884f22a6381c8c084570d3a305a5d6cbad05a20b749858c22988f06dc2da85ad037233dc3118183082a3352559ccfb130200bc5ba86a9006200cc01a8b450b7e16b426d86d907120e5c2dd8b5f180a303c5d68c15095e311c3c783090a962acc6114c47983e1c146144b7593022dd42df80350b5a00bc0188cfb168a136c0198389072e311c6334b45810a12245a24cfb8b6a16b467b82bf082a188a623c4150db20dcc3c783088c57194c3154b75930200c401a85b50b5a2dd462384150c4633dc67d4c47810a00bc0188033006a311c67dcbad181e16b42dd85450a6605f44944c478b7e0e241cb9447222a311a66ad1c712312dd64c08031006600d40068b75010a16d42d681bd0372105415a862301a23354244848b21be11140018cbd19ef060c679c1b9036e47aa66ac5ad0b7615142d685b5082a188c2dd81330ae238c25bacb7505792d162da85bb026615c42d685451822303c5a28bac96eb26040188033006a04cc1c8839706e208ac1a4868d0d022dd2623ccd50cb6478a5bacc4716e933561c483970da6478ca0483729303260403e4c67871216b436c86d70cb61e724c0c0850b6a2364633806100be2e84099839b072216ec0dc8cd108b212441598e7d0ae22dd46798b9913023352679c39b0722017c159806119e613a4a274cf383722e546608981851e2602668ccd1194a337c2748c1b18b5337e5ce823b171933462da85bf0b5a16ec00090d909d22e2a65ecc070476305a652cc5f047633324c0c91f12a604dc4c04c8b8d0e1bca633d42f010a01f4249848900be39f45ba8ba1188f16ec2d685450b6a04cc2b88bc517e22d1460dccb9047630da5f8cc35047632825e2cbc104762eba5d0c27f27712dd62dd85ad0a8a16d4099857118b6315c5d88b458ab214cc0be8a12843f06e410f8cd116ea115c60d8ca51742311c016865119e6) (q (ReplayFast.packedGroup 6 0x4ee2669154809300e41444021843e18bc2df85b5072216b42dd80210ca6012494a88ed0c561b7c3e086a516ba04ec34d86830ade1fe455987a5072216d436f87c118e61d4462d47f98f1e0e6e20a87e28277012494a86a5072216d4476862b0dbe1f042df85ad0b764a4c33486830ade04ec559839b0f4b08e486c8c4d0ea3155c396c7a516250e6e6378c7318b61c5c3d287511bb504ee47692930d06012494a86a50c5604ec5c2839b0472139c62d439b8b7e16d42d685bb09ce436209dc049252a1a9431792930d062d74350813b2872115c1c885b511da18ac36f87c1082a16fc1cd85ad072e16ec0de81b9091a1cb415e875304c20acc0cc80d3008a018c1a4836b05a201dc406880b109a473c3fc90d9250231323fcc239041e194462b4753980a08e460346a591da18ac36f92950d491cb632983890b5a18e434186d50dae50ec3ce91cd21524c7a352c27f174200341cd839121de51e2315c459252a01243298c6b171a341411c823d174209fc0528c8f1792006c10b8ca928420b4423a8d010ff2510209dc1b7050a299c05f803b09a2125a024c653251218bc0248b25165a194c2da8391072e16ec475857306922d4418c855b08b22d243e086e1159501263178b2d009204ec5ae803d174104ee32981bb0b6a16ec0dc88eb034218ac09d8e7d001a05b4952856e82770c34317865311d62d4433d8efb165206ec0db803f027604a40938b4d0a5a0b4432787170e5e23943b88757256a155c59c462b8b6a16ec0dc912f02de0a1e035856e809318bc1c485ad072e16ec5908049014a2ca409d8309169a151c29a82dd156904ee31782870d42116459c848d1692139c59e40a580822e82024c62f164216b42dd8545166a14cc024862f0ca616d41c885bb11d62d4434d84590c761a0c5a487c10e7e2ce42b7878f0aae2d543d28b08809301243178b210a6600ac5968653169a19349368887111a23a44758b510cf61c5c938872d0fde0b743c086a515422ca2024c62f08ae116c3158b388043087c31781bb03720294010820b0cbe2e8413f803d00725084006801b0082085c1688049027650a45a08b21169a191c23992610a66223488688b911d24a3c9388b250e2e2d44197816b02ea05dc8a7413b82762f045b88ce71942064c299864d1fe62234886942b020904ee120847f16c62ec46378c572522064c299888d221a04140df8c068093087c010865f04fe085c16880a528422e84020803d0036003401c820b0c5e16d42dd8aff289a4a6c2b980490ff604ec5ce8b83174e2e4423f875325211fee5f68be117562ff44088bf8827704ec2ad8ceb19622f443238ff30ea7443c947413b82762f443a98b7c8277011c2a481b910422f045e68bb916b211fc33692910a623894045889114ea04ec3fd48218ea62dc45bd8b6b102311fc94887f98e2e1fe23a9c187008e022c4d98ca1195a11fc92e881100ed012600d942916422c6c5928b1f251e037c045804f1ef10086052862f14de0084a268b1f00922bfc592929b16a2156c2da85bb0ae606e43a98b26809302943178a6f00422d04a268b1f15fe2c940368b39289619bc5938821051a2d7a010c0a50c5e29bc57f8b61142a00840368cb900ca51442778b6728a50086052862f14de2bfc5b08a15188600840c380490b6a16ec94d8ceb0ae62cc4405807708ae11a42298cb89663473c6ed911b19712bfe0dd85b50b7606e4034888906564c0c2b78174942b091c3178a6f014a2bfc0068f9d28a62854a2d8c36942b13bc50a8b8a95ff0124123862f14de029457f8b31175e064c00f847f0b7e16d42d685bb28ea436433793211c4d2cc632e847f0b7e06ec2da85ad0b7606f401f947500324364034866f17ae061c2ac8e27113222e48b09381087a133424d4aff88fe29bc2da85bb28b223ee24c89b6814b18bc0528b3111f62bfa598cb3113022d02052c62f1416082c32f8ba104fe00f401c800d0036010410b8f9d05a241ec052942916622c8458d8b41032a2214299888d221a04140df8b26814b2e3c0238ba9190e32845e08475033a01dc4098891014a12ac5ca86d89753011c23f8249176a31ec0c9875511092e565ca8389072e0c142da83910f1e1efc5d482490e02325a5d4c5bb0b5a15146508bc10a661b845864a0b94162d04596823f16612e56647824919c52e3e5ce8249171d2d765ae8b29165a08dc5984a67836e06f45334b8d98d608e46254b85800208e462f4ab3989e08e463b4a6f956629bc5a04b758fd21e723fcc7f924e12d9e34582a325312d865f6824717ad2d7e3178b3909de2d243459298954309fc36a4a0b94162a825aecb5d048608f46164b5d98a608e46184aff990e091c61848fb849223ea559cab318c608e46214ab38482091c6164aa1990e09046294a6f965a08ec5944a0b849208f46314981848a092459448fb9682090c621462f91f626dc317869d00be511489a8c9a92ff056c0d5469d8d0a463a317c8fb0d3a2d14317897f0d42260247dc69d168a23ec3178a0b12fe260424985ad0b6a18840cd81bb037a33cc522c0791565282e34e88fb0b6a16b4505848928ea188403d819b19e5282e5a2869d232e017c50a9295141528560de81b905420342505ca0b048a2e7465c84ef19c5282e2df85b50b5a16ec86c8b8b09de312a34ec8fb0c5e282c34e8a45142a) (ReplayFast.packedGroup 6 0xe9c2014e5ba8fa396c18052598c020f8c84b909124b151f61808663060930c61628c30a8af0934a2b478d8ba61af43c654798606197c6ec54758b6215c2675cceb074151ce0188128a8e34524136546d87ae1f24201416b80c605aaa31c60b03e151762f084d8a8b7182c0b381f0a8b31a343b554578dca218a9f9c805122935f69f983429ac335d46b082451af951562dc85ab0a894efe9df8d4d1e36090479754198cfe5062a29c5270ae1514617c93d8a89f432c2004f599eb214c479d54478ba2511a454c5fd115151362f590ed050a1e82a25c5d10752511e07b81c4a88308ec78d543f82ae1fda9b6cb1326da0302a1dc3e9082d4a9e34092a70ed550e62d880ab228150ce1db88dea4bb0f8c300925d27854e661ee9398a8630b1419f4c6b80ba31aa9bdc09f26f550ae0be8d2ea85307b403190a2823f0f0408f80b1039d509e03e88db0062073aa10c05d02d5507e8ea869b28331a043e04c0f8bca303aa0bcc9919e20914628540b993233c41248b56a7e71a3c0328230a60b1a6c8ea868121e1492e9259304a7df14ac2e053e58bf60f8c594813d24b94f169e28243047a3c129e2cd4b046e35229dfd3bf047e08f46aa53bf9e4609246a553b996ae08f463c52d38d024b4a9dac2ed07414e9616383a0a59b016c966538b81e206b27c1cfd71b0a090c7c15383848a3c129bdc80515f54de602e8170a6ef0fac20b536180be383288ec60d22394d5e02f823299f70fd467d534b986a24229a1c3f3211d315e2f28c56a68318048d9533d8ba612c43c547bba64e1eec11680690ae92c563e98b14a17318341fb90b8a6730b1c0718300a6430eac3c4531f8eca1f02908d21118554c2e0aa81aaa607047418352f186c625fa977c6ed23054b5e28a8e1a99f71bb43758cfaa58b1a3c62d52bf8e76317a952c38f05154a5e2d38570a52317f49a1528f80b6018c0d4527184b20e82930cc43122d04160ac84470ae9040608280050201497684981dea4b32cb497781dea47b169c2db84e0a38f047416391c6a45330a46158892a3ef12cc7fc51eba1c22bea8f1c5a527050c5e0a88316a39b016c0404cf7816e33da8e3c14b26d5463e0d890ffa1fe06aa8b2c51f247945860dd82c7211d453e2eb83b7229e07127bcc0cf1ef1453e870888ea293216c41b5145a77a44f68518091193544de0348230a26b1834858511d8742428c88dc0971935443e39f8304a207043408f8018a1df432c2014c638bc2318a86fc3070016152286cd09903c1431e2528c9aa17344dc03292c4a13718cc96b4fb3872a0e1c1814f79819a006273ec1ed218e05c2703c2c90e4d376618183051a0b00f410c4d01858e006267dd08f059218fa60dc5e1084a306c2a14863987a0f7c4314cf78bd2075a679c04906111d8e08e8c5e8ebb1d8c3ae4ceb8946129412f4ce784b20aca663c405198e0752671cdd90741337e01c8f0a99a301941194cc7806e02f2660c1d5080a00dc9094cbda1960dd2658c2c9074132b631b86330edd3006600830899530e8412b863e994b51948d94c9b83da428c03180d4992f42641fe4c8787820b9c7b34c7f807610f263dc01702e131de390863e98e7144c7ae4c6f89a2144a635c05b1565023e24e808f0929319e02f822c98c7109426c4c5f884a152262dc60d07ee1f0262bc12303ad314e376863e989f0b9c145475d8eba18fa5a4c5e51691313629085429897095c4284c4787a24332621c807080130de3758850986b201c2014c3187de0e82616c85b27dd308e12b86b4883b00e420e4b9d87862e7260fc13d0bf6077a60dc5b709b1303e1e08123016e075a603c6bd276930161af837498030e541454bfd8516094c15e4bf9822a0f0c0eb4bf5878610125f8c3e126ad23d63bb88f497072dec5c14b7d8f962df25acc7cb16b11e9623a87a497db06dca0c4be98766502a5f2c473257d1b7600786dc97c30f849a14bdd8cae51ca5ecc3f127892f5e28f93e497ab0804a0b4bd18c024d2a5e6c3c926c12f261d79340978b00ac9304bc187662d82596c60116592ca61ee8b2895f70edc57d4a7580c229d25dcc02d1c0d2ed633194209763173c9c54baf877e4efa5d6c47525212eae01592f097531a248814ba780ba49625cec5e526792e562ee937897230fa485b4b8fa1921e1a5c6c3bd03a52a861778aa094cf1984533400b8082002a42ec3bf10b92e2e2f593f288a701b42294b85808248a25c1c60d01822c4c85886870edd2dc61f1909721222dc25bed387230e42025bdc3e927f52dc63008b2d03be1d2c099857296d7171c5b3c5090c312d8e9d2826696c31754a0f4b5f8c0e188a5aec5d50802432ca0f4b598be614149bd4b4d83aa505405e4b49880a07540489126966304840eb4b2d87c61ea2594c5f926712c9630090972122077c18987a896430f1c9bb4b1f8fd60302081c3c303a50096045802502052c6e2fd813703bd2c4e30683f70f792bfe0a983ef067d2bee2eb81c695971b4461f4ab387ee3eca269c4c509a6170211ac23503d92a86072917094eb12249644a67807e2bea50ac491254526ce0168651084123b602e80e3033e05c2474c137027229a2426c6890ddd20860f981fb1291204600684508ff742e44bd47a5832645123a8c751124203dc49d475181fa03e448c46a5890250c2315c48102750a263e8911d0f15))))) (q (q (q (ReplayFast.packedGroup 6 0x2082ac4d589136d4a1e2919286ab030b24ac04c31837230c25aec3b316b951b61d5946c9f37149c7cd49bb8b8e17144dd55a1aaae0dd2acfc15b286149be8aa8435232a19841834b4d8bd643b40488b4c8db7196c93786daab3b195432c8302ab37195c21d55998e9e2b5aacbc3a9074e28a2acac5cb0b8e17145214c0180823002410c8211236080449a4821904207dc48c5593878a50243d055918bce1362ac7c2c707320b249f7558d8a8a151c39e8438ab1728aca1255898b1a24ba943c2c7250d561e32f924c9f370b1c7cd558587aa100aac1c5c90b96171c52455818e6a35a2aa8d5510b0616345755441a8823c1aabfce09125d55f662d83f710ea07b2654c3c1195155ee39a8546aaf314943ad8572949f17242e585c5149d47de8fb900eaaef2b4c5468bc1147955d64198bc0aae7197421a4c7f8cba31fa9f8c3c127e155c61c683830611555eaab8a6aaadf04640214a2b87520e9c1d58a2aaa9b018486cc033010120f641e81de9f9f0f5486c4f8b8eba1f027b9c0332399081e3bd82c5040d35ae0cf81ec9ac335ac7c58f730476091c6b04f8b9ad6092411f8d609ee7358c1208f729ad735ac7c58237048635827c5cfcf047236326b5cf8b1ef608f46b55413a82624fc100892498030f0401d803f1801285eaa68a190af6285aab6c2c7021203baab5c1550ae14fd69fa820303fa24d2ab4c5c90b8e2c02ab3cd01074155964518618aac750744e355618c1e38c2aafc63b0c661cfaaaec2211f994d2e1d5934b2641556e2fa83d52ab3186441e81e0aaaf0d4c53455559406162456a431b87b20c6aaa9c5c90b8e171457b555194321604503554f860a1c6c887d47d221d55362c185891609552e1d383ab12e531ee0098c7aaa9317443ac8c1eaa8f0054006812eaa8b2f04865948296c3028c3608b609bdf0dbc20b4a559bde06fc7434a1d94aa07cc50e55438bc646bc3ce554197c24374603553fa1ba1e2aa82c7292a0954f61f882c511e554ee1fa82bcaa730b0ca835537866644fa098c5eb02611d063318740aa6b1c6c3a0863322992f5e2f28bd6aa6717940ea5531877a4ddaa97c06302d954b690283a081a303440b5536d87964db2a46c0b10226073a902c33524094abe58983bd28760fdc30681ed065e4b3c06081b70ef648141d082af24f64abc0e740d380b65234069548f801e523aa95c1a303d954a6007800d01a5549e019807caa4b18243df40d1802e00540684c7798ee1702a91c23700015486331863eaa3f126428a53e18c124f8218ec3db069e0b0c18e520581d248320a1c3dd0e9e050c902831aaa3b08b46338069034d54362f481132a19546e4418b2890130eac1a68bb110124742430c8610525546609e9122aa2f056402d81ae99ef0f1c67b4b318bca0f1c0588b30aa2b08ec6d8551387ba050aa88c60b24c94f469e88416aa1f027c87642e3874a0b8aa86c0b303a1542e14282baaa130eac3c551d78d1a475a863c5b1218d541e12683ad0701541607882e2aa070d441715501a7b2505409654ff8162075a565c3c9159532f61ad8cbd179153f61a68c96a9f70f241d054f18bc21384a7884dea9f3197c36954f7815e0a2aa7ac62d0da21ebc3b08c4b235d53ce00b801501a953c621285148e3f1c7c3a054ef8eca4992a76c7250a4e0b3a170c2c305c149861eb9260a9d7122403f54e98a2a3d72a49d3fb0ed9051e1d4908a8177005c00880ba81f31cac2e780f91205050e2fc9492800f051c0038142a9cf17448708bb0a9cb0d6ca278bc8a9c71ac462148df8c661bc209cc139224521c6165834285ab23f441883af11be0b54447426384c621c2a70c71b0ed54c7e1f8931ea8b71a0c31f539f87de516a5b0d39f22922d82a6dc71b280a1daa358c3b729b50dfe2918521059d0abe15786b085a70dfc1698266a2470f743a79207165135f632d912295ff50040a98d7d15fd537e32c821a852f0a6404e4293852e0df414954dd8caa1a6c31d8740a9b720cc84e88df05b6223a2e8c3af0ba203f40e254d987a2100260fc3db183d535e3198740a9ab052c16754d387ba4e32437c0e9059d036602080d885bf20d443582de863b04f42fd831d10de077aa68c6550e81533e02d80d4a99b092c43854cb8022005403e54c9891215c2a20d4411e5d51461e29451082d531e1eb938c84d30e9c1344c538dd6314aa62c68b0ddd530e1d3826ca98300340945479878a51e43d054bf8026003405e54bd8c020f8c0ef54bb878a1cec2f187a0964b0f8c59254b9805e49a2a37c3e328dd52cea5992ce824b10c40929120a96f178427085b70a9552d6a0082a115fd52ce15480c09cb70f0c72d54b188ae2ee272dc1151cb64ef26c2c23f1b0952be5a78783168d52b6222849aa9570964056919ea953196432a8306a94f495418354a58c7a18e43b754a38a3e52862129120a93f1a3c3b75261a4c21eaaa4ec6090f81526e1e18c570246396aa4cc30128fa0862a4bc05b23e1525632f86d4a9271d3c3d651638a3e1784212854282c718e436a415d82c6057400c4cb18efa32c258ac68b04652b6e58a8ada9a9717848b14d499aaa352c11d8d48a9230fdc89e548f801a0352a46c00f00f95146a288b8a8d63025c358548991b600bc00980b8a6db17ac9cd936d0d520302635cc6b00fd521e38d86a30e7d521629385c0a907) (q (ReplayFast.packedGroup 6 0x4dbe01982f5034a532c096462b8cc618aa8e9cc59047e31f2886c27d09c13b063bf877b2989342e01e8ec095f342a43f04a1d8e2e1fba4d5cc8d04922d1a4ced49519c125861208c7092931dfc3be863e89b71964a4a869b0d0218ac26d86f18b7216ac2a185b3087e15bc67c8ca710a6002226dc5b90b56196431585430de252548ea869b0d02252433484db0d4e25846578cb30c92376c38b936e92c31bf432c869b0d024a244ce8c7112c23bec11e8c92933b1de43bd85310dc22be435e8b0e92c316cc21f85b90ade01c43bc877b1a1634345e785570fc614cc0c98a13082a06c24a4c045195633d468380230c96376c44a910524da2f14681914b17951bc6378892d89261a82378c659087e16cc2d585b9166e1bc45a7869b0d02150c2b78b5310a714c439fc55716091bc632c862b8efa1de48a594550e7d0116232804489b716f42d5949519be138226cc5bd0b56136c02484d8808b1bc4022862b168611a465d481b983202a60df818b01520404886881a8de318ac022847f08ce2cea146c82114390146a09892d135607fc4a440458c5600cc02294df01b20144b188cba80a318ac02280d90066537c10d865f042a0e4cb25805b0b6601740f885bd0b5609f4270828d08ba33845cf8bef16e612cc0288c18851b58c46514227aca64552022c457010a18ac022822708ca32ea113d64b0c56017c62e823f044d01162338044844f18ac22b85ab0b7258c4a248fc3233651da022d64b0726016c2d9805d03e2017c022862b0b561de43bd8465173e31945f786f1051a089c64482f506ce2fd460c87e30c462582113c67d02ee0c3c1138853248e30640ed91d28de32fbc63283930b661dfc3bd83990b72595437882bd0d0e0d9c1a48ced0af232242af8311133959565cf84ef19c9592e01984570101591e23c8461197518ae22b862b2a9a592a315d6472c8a115c23f8ca30cca03648aa95b918ca0294b298ce10c561924b2a8ce8aca716f42d580a52bfe137a315c47f2c8a591c65196250d1233942d985ab0efe16f41cf866523ae33b4adc8c650cd2115c7e180d90c56338435396552ca633a2b2ac2f7047a3222b29c52d05a21c5cb28c72f0fde2392b27c0a519a55936a4a8ca6ac97591c59b96250d122d2cb2296371685591e2399646ac9352545a35647ac8a11d45a184572a99591632c945aac871dfc3bd884cac83127422855b98efe1df4adc563f969e150c572563d8efa1dec3478768a0e300f483854598efa1deca2c46f98efe1dec37c47418efa1de417b8740a75b18049d6545b8efe1df4a2d5213807209f4909401d803a007c5ad563b847e31a2b1cc4b3083d52563bf8779292958de3bf87790df62d1ca4ac27f29294f563e493d4ac6b15c43b6544988ce320253dd449135925869fa8961135607d44a44a1d943a29eab19c0d7228158c62338473193958be331873eac5b06542ca562b9902016462a562998c2016465b46f98d121be2b13c6330ed158963bf877d0cca18fa20dc6490a6212b420d56238c8e191465756219f86143480d541b877e506aaf5c5d92bd5436602f90d8ac3f1984850538f8f9e4e3a144c5090d7a0a22b0ec6c10d7e270ab0dc3bd039d5866298864d0e5d585e2ab86790ead585617691baac27196413f8216856f105415b4f059a92091c1208f0491eb1b8c47a561187aa17d48d554578192515ab07c3b50d7e0a2267dc77b19f558362fa85c90fa25562b05c3ed1f15582630383e903d9581e1b98342a3a71564003464f8ca2474a014c0290c9e083a2a6c05d00621532b02c5692691580e0ce81951a5d3e0e7c1823d046e35cab00c4a309bd57fe13e800aabfb007403b4cdf84fa337a8f3c67d23cd57ee0c18d36abf33c1c78d82391a9957de016820e9f233e442988f84a1df41f410190eea7ab0f5c2fc93d528d95596ab2938e9b27361c2988d92abeb08dc6bd51878bea1f2c30c918716592a162598265150957ce2db85a90a8557c6301935e9adb57c46b68d8f046e35faaf8d5f1048608f47be55f19f1a08e47e855ef8bc2150a8e9d1d3084505062988140a9830054a6055ed877256ac20b55eb8a8616bc31155e9877e1e6a5c7c3a50d7e2e3aa0dc7df0f3942862ec90a0989f0f041ca8c4ea5fb506c369877f25f9579ea19875903bd04e61618138a6b30b141b19358abcb0fcc30692cf2bc707b40a58f78abc30eac35f937d2905577e2e5894aabbb0d341ff55db8d061132428c6c510a1576636587370f41575e064934eabab1f6c3f855d3875e0712ae8c06522f151361e4944ca57f047495f46dd836e1b72adfc1f92b7d573e1de943a986f096c61b529187c24a42ae6c5d916bd572e32a928897ab0ebc5ea4ba980d62ea25b1c3ad16c54e9e1d693a68fe7014c3f942898b920a22a27c3a9289d2a664f6858315315726181904f0601571e1d981c6a89f513c0e34f9b82123e6aae2c6610879570e2f985f512cd570687088c8ab7f0f5458d55bd80d24872addca671f6520f641e8618ab731a4431f55b7944216345784c7f89ae31faadac8890add56ce12382391fc9097612e86b49803300421b55b1875246aaad7c3c50f415596ab28914ab5b0e3485155ab871a0e0c18151a7a34e0dd2ad4c017002202f2ad3c5eb0f4156961eb88f4ab47025c1d042c780220b1c088949898af0f0c62b48218c1e) (ReplayFast.packedGroup 6 0x1ff6011873f0ce219ac02287790ef61ff43a096431a061c1c684841518421f9c0cc860f02811ff639f96430492324239fc73f0ce11d3638b88d68e7f1bec33546ef80661b7c022839d072643648e68c5d172e0acc147897a8cd705243359495197d1aeea1b8cc28cd759144ce877f0ef62134a4a8ca719ea19aca4a8675168e008c022877f0efa26ac1208c690d2249044d89521061a0cb45f98cf90012156c712467589125532338c4d90ce2230c6694671829232dcb228ccf103219c46428149196e591433a8cce8ce3052465b9645199e19c4630806d0df63e7466b4671829232dc35d8cd9193e19c4b228ccf0ef61bec39f4671ac8a333c3388647008a1dfc2de877d073e16cc2d591d71a1618fc66d8bbf0d121c5c5d5908d19ad1aee0a48cb72c8a333c33195b90ddd19d6124823f167e465c630418b8d761fba0a4c14909b2062c46187fd0cea2dbc01c82190ef6484c5cd84ef0e7f438c66b46758292136439f818b0cea333c3a688c30ffa334c3bf877b10564bdc17a8c85047e318437d94c519ad20ae2598cd90b561de42dc8bbf0a9614dc54a86bf15ed1ff60a4818b0cea333c66987fd10331bec66b47fd831605243fe827d16dd1ff60c5814919a6098439f8675199e191c21f80450efe1dec01384b30c56222ca62881918c2090459f882b12c22e6a3a6c77f0ef6230c66986fb19ae5314377cc61048208fc59f919b190919d60a484d9118619640c5873f02921364022877f0efa334c3778cd70cea1a9c31f86810d0a336c630874d19be2dba3a6c64b0ef612cc3158887239e1fbc8f3874d16051bbe3bf867f0ef61bba0c5c77f0ef6062ca1b818b11221dec3fe82a90de922460c58ec10292136446187790ef61c243868c6919fe08fc1cd8c8c8ffb13a45cf47a589b2230a0c5c4e702921cfc26c87a519ca19644618cf5095a192c022841d16f2009c3158887111622448e7881910261ff45a5804d00ee13a45d2882518da08f46488efb1796062c61047fd8cb210745bc85bd0b6616ac2dc925504c21ff48ab89618116029a3fec659008a20946368059250223ac68347a589ce052426c88c30e1233d226dc27d09b6085485d80be8e7f052464f87a50ffa328c32c877f0efa1cfa461c77f0ef253e2415c03300b6125404047fd8292327c2d9839309ce13a46558b931056316411f824118fa2cdc01988d92a5651ea3d2c4e719551cfe33f863e8c57009cb1c44db84fa48ea0a4c4db087e01143be8779029212643158ca31686013439f8663229651545e187470f4a064c29982f7035a4b9c6448ced047a2224632473f89b618ac6518149087e126402285ab0b72150c5728ce88c5705243158b3704823164760949519561bec653462b8c5605243be87790e7e1ff4331914b05ee51543a347fda92a16e42d5854309b610fc0a48499008a1dec3fe8cf9168e14c41208ae918d23b043708cf48ffb16e42d5854309b6052421f84990ffa230c4b08b4e918701142de85ab0ef214c457386bf0d7a2a448868ae08ffb136c21f84991d821ff2429d63716951ff62dc85ab0a861bc40228ae48e7f2ccca4a82411356315437d8ec1192118ae26d843f0292126402285bd0b56092459b9649292a18ac331914b083a515459184e1163a14cc2598ae08c572cdc21f84990b5616e4b1f41498c56052216dc1950aae43cc973414989b601141c585ab073216e42a18149194633a4298873f19121ff45f78853060a2f0c16d898e90a701740cf95268ffb3224298964b0cfa19d4632919719c91cfe326804526de2f0c5e2888d1172230c5f785590ff905262dc85ab0a8600cc022866f2c46052465788531c4e2fec4de81490e7d214e0228895220a2f145e7936f0e7f324c11f8c71292a465c67c86f18df6340a0a4c5b90b56150c21f85b302921cfc42981330ab215c437880450cde16e421f85b3026615c43be83930ef60e6419f87730d0e28c411f8c910df652546464a3198aa3164298964a90a71cfc0a485b90b56150c019838b0732214c55c8b0700ba290c62a807d1812067c18284051766085416d827d146206fc5b24a4380ba00cc2de838b0b560e6411f8c7d292a323403e8c0d033e0c145db8405042a09f42708b69096606fc5214b0797b608fc5ef4ab98efe1dec46196550df6439c5fb48c3806626f239fc1490b7216ac2a188c30e7e214e298853517c62eec8e981a320e11cfe0a488c30b6610fc2dc856f0b56150c01988530e7e26f45ff48538b6610fc2dc856f0b56150c4298b05047e155c63a48c38b7219bc2d58543008a389c44c88c3160e14c455c4b079966316438b83192c2d2ae62ac85b3087e16e42b78b048de31de45888b050e5614c429a8ab905ea2eea0a4c5b90b56150c0a486f090a716cc21f85b90ade32544298c7c8de316cc21f85b90ade16ac2a19495232e1bc437d8d0710a632aa0a4c66f008a1a3c44481491c4e465c0e08bf709de2e1a0a4c68f26ae0c342dc843f0b6622242b8882d0e9619bc27d80450ef21dec44a8899220a491c45c8b0700ae2c24b26853124da00140a44b098cde1bec5848531232e32aa584c9cb2c96060c6064b079112595437d919717ed05262ac89cb1612163c5838149030617248c35655a92a2fcab25c189139558c63bc877b0fc14bb63bc8c9925da3232a3bc77d0ef6504e347832d0ed5))) (q (ReplayFast.packedGroup 6 0x524b1280450ef21dec5768af115de1f1cb188cf10d0a4ee20c5c14901b2007417b914b2c4a01145db86431666062c0c98c892c8a1a04342848d10323254b158fc30a5a4b9a321c14901b2007417b96250cd20104022848f010a55340408fc302ee320402e852d13962f7a0c5c14901b2007417b86651666062c64095b90ced062e00e914b0292036417b8bb71666064c33280450efe1df4026818b192a4b9c296901b0482133462a89ab23c21bec648418b803a052406c82f70d4e589209dc14901b2007417b914b2c4a0114b10852d21524554247848d0902230c09d8bb719122ccc6408193009a4b9c35d413b8a5a0b4409d824916462cec5a382db16a61a1c37d8b4a82772f0c5a18cbb032a013497380a999da1a3c321401d8292036400582610276199468585ab0b72151cb108fc3091e123480d84ab19ee133c266818b09025894022801d2c921de43bd87e10e0e2d5a00ec77f0efa007467c824118e24784378401d803a0b4432280a916b62db429a804d0dde2dfc120868f16c902a6168872d082a1cbc3838bd3015230aa397cbc7183a02a629a80a88e5b0b443bd87790fce1cb45e98535015229345868b0b15aa0edc845472d8ef651a20c5c2d1178633a45a18b730a6a007c40d413b82925894332813b1f865884247848d0902062c6448b430c8632ec3bf877d0b661de43bd85b923c21a3c672856f19da1f842ab872d19e1062e0a4813b1f86123c332877f0efa062c599823f165e4784429418b829204ecb10901b099a09243bc877b191a1f843838c9882770524b1280d905a20114296813b091e1234240818b166632246498c810c8a013437786bb992a1a9e3478677848231520c5c14902761234247962503161a3c33b8249047e2cba33bc1492c4a1a3c324cb430c8708f4632418b829204ec240848d091e03641c58399060a04740c585b30b7215bc5a18cbb19da06742ab8a188317052409d84250902123c29682490b6616e42b781492c4a19a406c82d10ef259245a78b531676190c38b85570e5e2bf4588818b11c904ee0a480d907160e64182811d008a1de43bd91550276021432486770d4e2bbc12494af15f2502a353cc930ef21dec57c92ec8c93052406c838b07320c1408e813b010a14b4b128669008a591433f86810d762ccc6408c8d192232543538ddb112a324c324874c8d770e641c986810d0a0d0435d85b30b7215bc5978b5316760c442ab8ac08d771a143408819047a013463a819d25cd19de1c58399060a04746448b43033a281a26dc6fb2c9d136629684da883f11142b74227829219dc26c84fb083e089c05284850d7632fa335c3b7219a519a20fc66b083e13640a496250d160294634823f19191bf62428f0c8ddf1c5c94091f30e5d107e33b84d90292107c24886ee8df30524242954c8ddf029467046778cd619da043c087029119de33b84d9029219940528cbf191a5914adc963b19c119de26c81492c4a029433586770d77139c67a4677991a2d1c33f824919c119ae0a484fb010f594c043901a89b3136427d81492c4a089c33584912c8a19fc59d84e7169519ae27d85b30b5618843bc877b0fc219aa26cc07109f60524b1282272ca6406c04386ff0cee126c34484d88cef19fc3428c91047a31b2338cd0b25e9021e0a48665008216ac2dc80868cd71c243858cf089b7594c80d44d98e121bfc672441f89f6089c0a4c66b09f6136c03881492c8a107c24e9266883f13640a4964509b601c433580450ce2328c63280230c9612b420f8887047a32243a08ce92c86339437786770d751bbe5cf84eb19c91aee651864b09f6019c35d8ce50d4e1fbc38b8ced0d1a590235dc2a90df119c6335870909b3136c03881492c8a19ac27d849d0292591426d866b09f613644618ce10482499c63441498cd613ec26c81490ce2230c65f4671829219c465d84db0efe1dec1208c5d298a1bec6614671829219c226dc4db02925914338c66b09f613643bf877b118632fc37f86ba89b719ac0a484db19761e943848cbe89b719ac27d84d90ce21bbc26d88c3168d136e3d286fd16ee00cc33584fb09b216ac26d46fd8e7e20ac3d2877d0efe33d4344863f0cc633e429886fd0cd613ec26c84af15e91e9633584fb0f4920ae3bf877d194e32ac32f87fd8d1218fa39fc7030cd51bf62d585b928aa452c2a146ef8ce219ac27d84d911863382338c66b09f613643bf877d0b5616e433886ef1946339425686890c7e198c67485430a6213ec2d985ab1832188430a8af28ddf1c2433546718dfe19ae0a486710e7e19ac3778cbb0cea2d0a377c6592c8a2cec24988d10dde330a335c73f0ce219ac0a480450efe1df437e8c9d1976192c32c87fd1df61d045de8cc51756221c31f86690cfe1a046618cc90d4e28723fec14919021ff432c8948903332043fec685047a317237ec73f2c8a328c37e8c89047a3194b22945f05422e7c02395b90cc633a46448023008a067495446fd8ce219acb22873f2c8633941cd86fd19e10e6e3bc877b07351cfe0a4873f0ffa3274b218caa8ffb1cfc33887fd103219ac3838643029201142d587790ef616e459d8cc3199600cc4158c810e8210544de854318261f9c5f3936f0c1e060c9428bbc905708fc41548198cea590c5a547fd8e7e05243fe8819198520ae7608c5c90330524760824118b9) (q (ReplayFast.packedGroup 6 0x322416b93cf17850e7660c838b0b561dec2dc8537033e2f0c202839d1946151429986e1156d14de644839307322fbc0d5803124d20cfc632830f13110e6e65d8c19003a3114644838b0b560e642dc839b033e0c045e1840505ae0e74651854508b614cc557439d97860074622839d071600d4a17853719c2133c5b9828b037e0994513439b997600746228c89071616cc1c983990b722fbc2b881ab136e1564018845b24d2328c19f8c65209e0c3c1818ce905b22a9202bc39b00ad1a7600e8241048e30ba29bc5ab0b7246fa02bc01d18a214dc6658a8519e22ecc5e98057196a194422d8bc5110e473c34e8c7900b2479c940854f156a343a34ec69d0a6e332c5428cf117662f4c00e8c5100ae32d4328845b178a221c8e7877f16ae14cc2dc85ab0a8a20a4547882d18062da4571477f803a314411c8ddb18f251dc68740578a6e332c5428cf10d3a195c8e08d0f0cf22ecc5e9801d18a21dfc3be85571702015c44c863f248e1a1463c823900b22d5c01a8f9718060c6497d4b81950a33c429b8ccb08d211845ab892d19b92ad63be877b0d021da2547c5b30b722a3a02bd1e7088631e402b882918052a3e41494770af12a1629b8ccb0b6616e42338a850d3a0074628823b048e31e44168b56950b343c2b7931a8a6f0074628853719e208ec542453797662f4c00e8c51071616ac1cc85b90d064944686830905ba2a3c65a854b0a6e2ad2547c77f0efa195c31f4a85a4ce31e234ecc99003a314434e824316ad23be1c98399068201a41a1469d91de326400e8c51073a16f41c585ab07322ecca0b823717a60c0463c82d72972017c34e8b81028a33fc14584e1150a32d2477c01d282e23bc64c801d18a22a3c11b8c78951f52e434e8a8e91df3374477846d196923be66e8bbb006a11844778cca977711e46784bb3803a31445d98c99048608dc5ab8c79176f00c49344bb3803a31445d98b57048e1a84678447188e226da5d9c1a501092a3e67f8cdd003a31441ce85bd071616ac26f8b81051612c41328a8e95d30d6c5744b9f8a3e150a5cdc3eb29391ed63da8768972f0834135417982f23ab46a6817b1cc505e68e48d2502f234da5c9c01124912e1e1ac837496ff4a448498c3c96f30e94b084b77874a4e1222fc3ef02a60d8c22f4b6f8fd2231a5b6c7e915952d961d28b6491af425c848889b11ae4e3a5b4c55f1a1d2d961ad840096c318143dc4b5b8b5616cc3124b4f8c1a2cea47ac7cb11e92cce1f28b3296970d848b74b3f8be62f8247ac3e111e92cee3ed8c3a966f0ecca234b3386c2117a58dc3e31635237e46f8f1896470fac8784b1d834615d2584c6c117e12c1e3e795a495fb325cadf4af9aa7e4f0a57bc3d529052bd6842851295e70ad410c4af187662d82577c6c117d12bb67a385591d612bae1ea83a908052ba6adf909928492b9e2e583a92c212b962e483ab2c212b86162949895831f549904ab983fa584254ad57511992a4611c800094870d8420b4a3189fe12849894a1d8a264172481c90312120dec6214863849a032443144bb89fe12ea50cc5131ead281e1e581d693630fdc9fd44b9980e1af448288a1097126ae1d890c917612676305956a92c3178c2a248e5858a0d841f2833e91bf357c11c8f2891af04cc3a5857491874f14afc489d87d64f2a448c5f3271d222e2da862290a7180c2b7483d8c0615c2415c3e92339206e30388198bbe188a409c3f327f51fbe2d284048f4b11a423f847520451d3630485c08e83116c2338d9c8c9f00b4327473f88e636a2397c5f507b620f235dc6bb28651cb6ae08bc08df30d8cacf46f187e607b2377c3b71066427499e8afa8d774384a3346a78e5203c48a7418d813e47aca334101837e063408046778d0e4a62324c3251f61190e31986390dad18ae02f92f889b71cec9ac44d9876a1afc2e4878a85b74d34a494227806a23520c5c64b0c5505260a48eaf0ab63d420a4c5590aae3aea09dc13b1cca14c4737413b8a6a14cc7a040a98a8a4dd42a340878d52237c369404d805a1082022c5dd283500760a4801d09b200741138087190a0524b12866901b20b4402285b307260e642dc804d199e59143408685196e336c2b783412c52592c97382db17d606745df88ed167d013600e8227010e32140a49625008a01348a58bbf032a02a466b86890d161a1c65b962925ce336a054c227003a136c0a4404d803a089c0a4962501b20b440228cd90c8a013426d8cd6810f0074043404d8d121a2c3438cb72c521bbc66d401d829204ec24080a9009a062c0a480d9003a0bdc8a59625008a1df41c587790732443c168852d049208fc5918b3b165e0b6c3478b52827702a4026818b027601143bc877b15da2bc4577963104921f1c5ab40a9809a052406c801d05ee010402285b307260e642478f7321b255340408fc300ba4d7c19f8b0703e22bac561813d14d9013609d8149008201142d987790ef6013424786f901023f0c02e8aed15e22bbc9af96310f8e2bac6658559180501360c5814901b2007417b96250cca013405496452b721922054cb3b103232ea026c18b029200748a59625008a02a47e1901b091a133c5e18b4316e60654026864318ca1a3c6768ddb113a204cafe4643847a2d0a054c18b0292036400e914b2c4a0b44022852d0c8612345e18b4305b602a2321c18b0276) (ReplayFast.packedGroup 6 0x537c0048dd504c209ec1388fcf101a202c40b91cf23ce052482e8f5b09ce12c47b480a70552022406d81e52acd417624686a09f9f012c03b49cb939620947934fb5a2ba3d424e5c23b1ec6272c5b9c05b1e25272e11c8d5c912f1bec7b441c188ae3d0c0e08f5103163c9c8cb8f69112e3cd41228f17168a1bec0044897a32e3da43378897006239c44428887239e389c2778ebb1c3e0a845b94897a31226f40bb81a51d76272c2998e70831719bc11d823f1e2e3cd40198b45233626f40048f6d1d7614c471389cb112a05f48828e7103160bd46ea827d112d07062448f5b03823c9c11d8f17168a1c2400441c1a32e1a447b481c109d6387a7d8c06300ce05227d0c095098646327cbc1b70c12147c26a8bd69e9b1434a2e4f418796569a782c6550ca61e62760c3650ed905c6008800d02e13abe01992ca9cfb0f545b24e658c123992557c3a5155d138e00e84e2928f00744a34e6783724d0a3a0c4690e81106e236841a82730d4409c4e6582b653ba731c01d20bd394600e91a09c4b17649ca4b3f8f962cfa5f1c60b17c538660ff944a96970f945a54b9f8bb22e7a6edc7cd298d136e1e284da8d57179caec42dd8ca257da014c2dd0051132626486aa951f19645474c4b8d92312a6ccc4891f69312600e8c48965700745954c45803a311226cc7d109b135e6a148e7c9a9353d45654c01aae63002692c3972b1d32f60fe955a86ef07fc65e42d386ee0b4a643c01d190d343e00e91129a1b1834abe4d098c12460c12d8bde9a0718245ef87bc99ff182467cc3bf07d62cea393c2cd0e4d2cee3ed8be9167533de1e5862d0da202dc67b914b17f933d608b8cf6986b148c2a244f787a6166c2ce84f7052a22ac1bc8c34977b2ef44654cf18596053490f4bbb8fb22eea674c77929f533961fa83a099bb3dac1478e2099b70b0ca8c4cd987aa53f460f46f78dee4f1a66bc3a921dd334e30287be999f0fb41a44ccb85660aea664c0c90dca13fc7284cc58a0a2b9a661c6e109fe43a265fcd79047636a265bc1a30ae532d61d485d50389328e3948ca290bf0934372885f118932ce3e995e0911716b44454caf8e9e4f52597c23b165d32ae3a485d9266d2b062e48ac0994703c48504c9f8be61eaa64ec5c92695281e2f58a06992f1f145f04c9383ee1742644c48f0a9131f63d586ff0c3131e60c781990336349263ac18f0332060c6904c71920a242442d880729860df41ff4c6da522421c8e84c698bb64d6a630cf051a923c8c11c8f0e98bb04cc89148c1836a17fc4604c598a1a187a460c4a1118131561d781ff29c93146286862698731fa48834c339f9e0dd2548ca911e4130be3ae917e984313fc9ae4c1d8e763e8260cd61d12de1af44b94c138a26145424684e0981b1b443f04c098e823662601d46503bd2ffe2ec8425222a16dc2a24bfb823a42825fbc3f3216d21465de883084b7096c4284bf381c610125f8c3f317852fbe84c8c3c97d719548854be9956e1ef25edc3bd0bbe4b6c5ed840497cf428ca148b4897c7149c0af857297bf1d843ad863e97b758245ab8b9097a70eac9be8402979f0f2c2f5812127ed2f2e30287dd07d61ef25e3c547286a150a5e2c3d703fe0e942eb87c929c92f0e30390b7214a07b25dfc833213a50cc8618788977b425c61e4bbb8c0a17743de8ab70f7d2eceaeb8c3c9703177c9e04b738656319a5b4c6050de92d5e048803721492ba6851838303a92b8e2ee86070796101496d9415216e07b404890a4956f1a1c8d19106809b1944299804c8ffb019c22746a98d521ff23a3c71d0a7a1d1a55ac3e30f8a4e32558c3ab2b090096a19802515f52abe0fc8ae8954f180c2aa4aa58d160a8c324822e924f1dbc10387688ff700ec63f843d0cc21e82355c6ab23d1131622886390951020e2db91551f86036404184c52166047417b92f4898b199426292b5010635443fd9155097e3d1c23d89268ff7064c0ce8e671a163caa262c08322aa12fc2df85b10082002c06c8665154a342c3fd85bf003a1312552c0830b623f0c8aa84bf0b7e16dc020800b01b2007497a82f70ff6131627193be8107455425284bf098a16dc7e180d9008219945538aa5010600649438f9b260e3d1c7a587091e912a9602f8aa500c23c7c11f8f48954f45540208081142a12fc7a3805b1c3213ac8d28f4c8ff700747a38d511e920924120847d1e563c7c8898c8700ca01a414f81eb0ff63862552c0611e5619c68cd867081ff018407f4947807a251a547c03304352a1601a8436868738341a1822c8eff23f4181d0912521015e4db805706061dfc542801d08ce499c1228c38950b499ca24477f8606015c00e8a850efe30ca542c01d048a08fc6174a33a1fe0212513c34d29b1264698e8570931316cc3bd85b928b258d243ac743244615123bfc2450476315216cc2d913250c0e35083028a6f195ca2d439d8ef20e6e3bd87e286070074622805719120c0c1218b428607021402b839b199e00746228c89071616cc1c985ab07323064181819f06022f0c202862105ae18545588a332c8e06fc43a8b7319da52e4632834106222a9a181cc190b6626dc02b839b199e00746228c89071616ac1cc839d194618840d58615209e0c0c67482d913210e762368cce873700741c583990736590c0308ce50a6e0e741808119010114de030801d188a)))) (q (q (ReplayFast.packedGroup 6 0x13205ec7ef03d901360688009017a01346ae40bd81b63c9c0238f63184a309c12482471e6a02f478b404d809a011c7b1801f0381036e0238f63048208ec6ae8b451e2d0346026801f008e3d8c0688f270482036a068c04d003e011c7b180d11e2e091c06dc1c11ab903460238f6301a23e7444b40d1808e3d8c6128c2700260034032805f00da387c6ae8f5104923cd48b480d104e2272a068d169042a086417386330c6a44fc117825f0c9101360268d5d184e30940238f6304923cd41208f27048e3c5c05e80090e0e1bec7b88f691f3a0a8c9b9800d056e0c7c19291691ecd02f632f827f1742085c007800d05e20b9c991913f0c72097c324822c810749ec05e404d809a3c9c0238f6301a23c5c1228f350c5639c40418f510cde007c7a18885110e473c71383151d75034602690d91e4d020e3f9804d809a3c5c0238f63003e3d0caa6818b1ea10136023823b1ec5011e0418d5d009a39c402381a5010a020c6ae804d1ce200c402381a511b2387c249848b01b5011e0688f17008e04a4793404d808e3c9c0688f17009a04a611b8f34809b011c79380d11e2e05ec0418d5d003e3d0c0268887239e1a84249848b1eb63d4427491e71c3e153c0a484e700b6068c7b489bd29963eb40b682a9001e0c9c0f38c9a81a3020c6ae8129028219fc7b480831aba04fc06841418106357409f8f51006605ec0238f27003e3d0c23584931eb6050477d919b1ce23db45d58887239e479c27481491c3e068c46c414188d6020c6ae813f1ea205ec0238f27003e3d0c79a81410a9e15d48f38899117206440f78e70832314ccb1641419e6a020c6ae84931eb605ec00f8f43032239c4015819503ca3db4282814083cb3d6c0418d5d168a002437f92dd1ed1064679a80471e4e020c6ae813f1ea219f492a8a8f078205ec00f8f43184e452c7b685312c963aec4768ba7013a30c20bdc0831aba007c7a1845708b64a8c7a84129925a3d6a041c01f1e8611d40238f2701063cd40948efb04723c5a094c0471e4e007c7a181290012192c7388ff30096008c0c987548253020c79a80471e4e012c00f8f43004608e478b8efb2c2639c417b81931eda1d545d540d189ce3d42044c06303ca0342041c675008f05ec0448d5d003e3d0c0418e710056209470f80470322203488281288323119403b417b811235740418e71032205ec79a88291d7502264128e1f00be022445d8f50811313bc8cb8f688107020c044868510163574229848709c5114e4058d5d0112153c229868509c70524414913709c63cd2405c0890a9e124c8d6854d02910226044808310163574249862a9017007c7a188291d7604a444688b92b963db423a81870a621652094c01f1e86572c5d68f6c81073d6c04195d128be202c70f408381063d6c15184eb1ed102260448d5d1e6a04a47a884e328bd04a60448d5d1e6a1a1421f81292ba245e489b822f1c3e3aec9fc8185035e15d44f980c913c104a641281291c3d138e6128c2704863c5c01e8f0b29be0a7c176908e825313bc1518f6881132edc249848b1eb6138c7a84083904a387a00fc0891ec6007c6ae80831ea22dcc8d2892b1c3d022600f8d5d154a123c7ad80891e4e465c3818f688113022411d8f1681132a9400f8d5d091e3d6c38480a50011020e00f8d5d142a12145528f62803f007c0948f6301123c5c77d8f35184a00fc0418ebb1ca219d2041c01f02523d8c0448f171df63cd40ce8071184a04cc0d7823d1e4e020c4a34675847a3c9a044c1291ec602247a88ea3102d02260948f6304723c9c41286851c3e2ab404444e3904a19d2094cdd5003e04a455282411e4e138c7a8866f08ae19946878d0b203601a479a852d2c963aea094c2411e4e138c7a881291eb613a470f80651a1d04a66ea84cb099e2a94213842504823c9c038801f007e343c685801500d206bc47b81289a1f007c01f8c250492091c79a8d0f1e2d138e61284e31bab091c78b4aa5803e2a9479a8cdf1e2e091c11d8d5d0c563c9a66fc6651a152a9600f803f0492091411f8d5d1e2e3c9c75786651f86047410d49cb954a24aa33ac4e91c3d007e00f8f63184a19d46ae89cb1ea2337c78b84e304823c9a66fc01f1ec619d41238d5c939719d46ae801f1ec6272c1248f349397007c7b1866f1ce219d46ae847f184a091c78b804123323db429a8e7b04823aec79380691a1d19d633a8f17003e3d8c11d8f27232e3da438186fb1eb650bc00447f3a4ce3c9a33ac01f1ec61fcc23384791ea219d47ad47f38fe63d4424289b68fe72d14004801f1ec61fcc3848f5a8fe7007c7b1866f0cca10746ea80351ce2123c8e680811c3e01743f98eba83cb03540f295a291a31204185480b89d23d4200fc01f1c3e195c4058d5d142a12444688cde9017007c4058e1f0cae272c24688d1256a337e7b484ef1ea1272e70f8f5b09d23ed2405c01f1c3e202c75d806b1ea2022432b848d11a224ae2778f68901739c40c9801f00e204cc0d480831e2e202c40bc2391e4d202e70f868500da2ab406dcf51011313a47ad4083801a020c2ba81491255020e66f8ba1087e1a0c2419039155a3f0c0419172803f39c4044806300b6019c0328ebb1aba3d44793817b003e3ec42348fcf23ba479a044cc27184a272c78b915d1ea2398c79380411ce22dcc6ae801f032611a45d08cdf1e16) (q (ReplayFast.packedGroup 6 0x46dc9ff8155158226c41e394070c1613241b5810d27ba42ec08a93bd0b4e02ac00c80670af2521c13e830889934ffc0aa9279250e4ffca0392791362183c560860b09921f948769517242d13263079469099220244cf5287821a04547c493bc901327444d68983138e20244c944c9837217ac876939b17161324366934490c31ba44309290a4f349e4942c9ad2503080c4a5527996f649b64a59251840224ba924c015001a04b2923c6e11151333e1158ccea42b4f5c31352138a1a109424b51f387e62b8a291c0b10031043e291810ea3d71c8498b51e98d9a1b1c31f51e18dca30828eed2ad0e46527a8ebc3f304a60f1c8db80bd03d23de418b9439214502f60a581070179474e2ed861b0a1a389a8e7c05d02e9472601a81b0a3831adc91e51bf886215228dbc3c72919238e91688e2a36b02cc88c51ada1ba2ec2457c5c90c3222bc46451a381b213826c2c2491b094676461919d277d4686138827b0741467632c941ea2ff18ec31e86f318b545d608980b12c3545ae2e79508a2d317f4930477d8efa45d2564cac9026a29e28aec03d04352fc62ef8bf081ef0f6c09a80f72bcd455e2468542a29f061c75e512d892a1a3404751238bae2f223d3c58714251b9e1658f788cf31b9c3d3867909e1444e7bc94aa86370b0c18d4465876a119236ecc9b0dba144a493ccb1124d44361ab955ca1ff0634aa850f387620a22652c3551949311e6238788a1e317943aa4b8387ee1de40dc83bf169e1f6c5c182af25422c4a877c2c52969439e3ee8b80a1c32cccade8b4a9f071ba47c14bf787e6578c5fb50d9a7b22d5c87650d78dd213f49a350cd8bfe1b940648c3d22763082864c5f309fa128461e80c90dd24d3a844c3d721122f82861c6071d4542be3ed936ca1530f5c1d3908925212c1e28286e1160d424e282960ea11f0f7c28280c92c1942360648e20a10f22bc5b3507781ae3882838c8cb16d5043e08794a0a0bf1f7ca284191832251b254aca9516d5417621494029fdf1a347f75039894612947b4cbdf1ed1405e33084349fe70efcaa147998bc646bc3cc4fef88aa4614559c06715650b361668c528f3b178c3ce8799070a1b2c362875d185e35a46294fd3877e1f6c3ce4e078a4a381a7b1c3e90c163d8c4154fcf8ab640a20f8c60b282207c27dac5af0a46046c7bc90a29f631a047d6cf8f0d353e4e03c90ed016702b40598018956f1ebc55b4f8f8caa194c7a04ac183a60e0c9fd412182424f6225bc90f113e543c25b41658bca0594a08912718f9240e3ea83ab0b92240c5604f89812206a4947802f00310486305851f021e04845748bed282200642238aa495d3182c28f85e5036e07ac8518ae928220e4c9804f83849a18aa7b8d11916ae118a7b6c7791f2e045c5034f69a82254427b3c60b10560fa487693d91ec72d5c0f64f5b8bd6147c39d81230a8d0436293815f021a3e220f4c3f31ef207a267cc5e319f13d4630688169cef449c73b4f43877a0fa45f34f35879617ac3fd8a07007e299c21e865d1e813c9e3e784009e2f49f487693d916ae4b3a75dd3c309d651ba757c4a30c7d3a8e2ee87df0c45343696791b51a19328e84e88332866328c4474e7b8c064992738d125003210c42a24e638e7618b2728c55b1659389e02b85c09c3f4ff42b04dd5889a113c319800d0871371e21c8b9e9ad715c46aec68d06152fc61e38839015610140588bf097b31e8c1868bd89a271db400f4d0f806a018403f4bd38d7a1f4c2e98bd299e71314007843897770fd45dd4cd98bba1f8a669c6e511f132f62ef83c710722d5c2024c7d885a503260dc1670eca54425ecc76d0e9e007a4a3c2c506c62f620c6c425128e1ca460d95f30d6e06348db4c5989fe22a2623c7290f161adc60d4c27900e2bda612c6010f592fbe2ef8620976f176c62c4bab8bb644b25b9c7650ae92d3635e946696771f743114ae587e22eea552c60b26bd2a3e1dc91e481ff1a3407f4a158f5e0aca4fccf7903e109de62b81230786526c13b8300939752ec39d8cf2937b405c6e0823d1fdd26ce25f88ff22d9251e2f0914f111e03c4483937b24292376362863e8e271c4c46e93c292570eac623932091db23b41a88355155523b64fc834d140522ee2ee87a080b3016422d928124f226ca44cc4cd2ae5225e1d383fe910f570c30c486387a646aa414c3cb1699205e1f583bf0bce2cea405cdc9203a08f47fa47ff8ab6155c76a47f384b245023f7c1991b211fb600c8127025a02aca9947b9807a537a3aac3c703a91c1e12982b28cfb0e3486b41919102228c43d909107ae1f342f985c918fa064233aced50aae3b72337c0412331197e4d3894303ea2572324c6e910c518ae1f090ae89ef177c92144e3ab5635ac1834291a7da0a447f382391b710a46123823b1afd0886110829088d72fbc8b544658d7e0c7a229c5050dca032427b8cbc864b46cc84c9076863f14142e4909e862b1b943ff42f19f1e364411c8fd2856f0e9466c425f872216d43df42319f063f5c7c982391b2d08be7b2823b1e5108b668982651b8d085e8488b3e83cf1f5457241e58782081a0e0c3f519a506462e487d517a5062e92095b482f7179c3d04141a6e64c9c3dc412987ae220c9c640db84223402068c01904b247b47d18230809b01ac22a404781be013c3f6401f808e3d8c00f8f4308e6) (ReplayFast.packedGroup 6 0x126c24b865708792bd67cd86090b4e15c42238f8892573e6c0ac8f888cc74dec03286090ef6183cab1892b26b24be43ad876117be47a47c78f4124c6198c57a85eb078e06dc9be849d23fe01e42918bfca5f34dbc30481050ae6149c97c492ba6f601944d8810d268624ac2fa9355270b141430c4ce58ef6094c672537d816e1b4426e5355a6aa2332495c959125625929bdc60f00ca4d3c0db877b0c12147c2f285c1021a42145ce87550a263f1498f871f06da27042848f2ca6eb13f44e153738bea55629b7c159029e4be29b6c71f06da3cb29acc6c721a63d02476c6af013212a238fc71f11da2afa965cc8b0f7d1c7e476871e955305a40b080188e3f27f41ad8aa8896f2aac56e872b15a90c263f58c7280cb274c84292fb210a01944d6871f0c1e4b2c3988b3107ae17cc1848bd7022e2f4420c8a07015633244e084b711221eac3a586df04de15d422291af23d2308a184d08500ca1c7c1848f5b0be604344e088871102228c5b352fb8b8e2702184c3c703a60c2297cc52321d94b7e167863b04651c7e0329085137626b4086860f2596558c9a792fb0e3e258c4e092df25f2421a96fc99f0be6264c96f8b668e3f434c2f58779036e182c858815527fe47fca6d871ea5f717ac39981151ede00340ac8105088e01e40d6935b06c61daa96fc3a51649421e5bf89829cfb534c4cc4b2587ae232c4698b25100e3c9a495c95f12ae24ac4aa472f934e266427e872e8e3f15d40ee80670a461d52032d08500ca1c7c5988e7d17a32f445eb4e7d80ca5622443c9ad12c624bc73e89928e3f558c032c065078e221c2f28b31210e2f5c08b91650cc2075c0558cc925be488c38f810527a6148a96fcb31078e179408b81d7015633248b28f9b1ede1cd45228447020a01bca0981aca10f221c59885e5078e043484395c3173a480420287ed088e26b44b1892f13260f545b2887b11ae274a843c309110f01948429569021a4d3c9ff95c313a6221c4e889c1210e4a3a443c065210a4d3c9ff89632ad2043496f84471ede169c2d28b711196221a96fc065210a4d3c9ff810d25f61d2c08292df1edd4bee4b19569165a24544518887910e3e9e27e89c09edf0f1c08a8f9b25f507762d38fa680cb0f1c0ee81d30c1e1f9408680651edd4d5684e89d1251f264c5d889c69edf1d0c7b790f1938e274439589929f13148c9de41dd83ba019c1e38b49269d077684281dd1f12558c5eb8b3117a34dd48b241dd81860f1c0328f8903ba2f5c2f28117166245940eb9223015633242ba41dda10a04340ee860b133a42c40aa90f1236e1494293857501561dac522935a83bb570c4b18bd10e9615d409981dd138e20fc84e928f13a143c64ce85a70ea92f465e889d29f13183c3f283c7021a4d3c8788f8900c62d227c4c0c30aea2a943a591f11d7a016c6af818712662f4448d40658c1e1f940869355015602c403293591f3633247c4535b8c661a0421e8498a6b32e749a75355a77a315c9a7d345138d0196881805b00ca357c794823d1e6e0bd411c8f18a6970b141a446c98d9e1b2431f5347a4c6126298dd31b00314d162c4892ea68717242e289c8a3474d948d1533d8ece1d7c31f4d859b0a26f299bc6cf084e48f2993c01d27694c4e0559312a2db45b4018849893f30fcc4fc53239dbe061c6cb5321885e57ba98dd1ed233d4c5e222863ea62702c4a0853018062281a8ffc0170a4e47fa513c3a5144d33260ac8cc8a5f7075c291c0ab0a454be61e381b704a60fb43be87e917164e6c3668744a5db28842c48b0ca5cf05642b88061035142961658ce897db0f1c2d385270eaa1014058812c97cf0184a754309a80e182c84283c7036e147c2f28b9d24022cc41848be717da10143f690a50726019c2e0857925bb12a431e86390ed54b2e3f48b8aa553182c1f990a303da057c7bc492b869a1cac49552a392c6085e0fb894a821b04340fb8217129542e69b993271735085e10b82b5217104360868962a54329dc3958a64a51f2ec44c9520383fa26b2664c14f0031085e10b87c3179a21b63e889d08b0f1f4453e450f94fe1f1c53e4217821a085c18dc963059307ec4974217a17242141e3810d0c1e2e348ba821721764f7408a83671f364ef42d385a5015600648868159034e016c02f806111ca15e4aa7838d05924f2c901850f1306258c66489c0842f260c85c821726c6274c0868963210a49e44e04217930642e45c689c713a2264c10b89d30a0a42e45d888fd10da0ec484289c10b0e23e41a583650dbe267c18d8b9a842f264c4e88bb1042e23f2943c77f176149e61ef80c921ad161e94390b922ea04342c389b724f202ac8865287829e041c0d55279a2ea586c3aa81070b52443412a963286371d2c18d510d803229149f150b9821a2ba64d686dd83fa258a0e7c4470ae104360dc860b280e49e41e39085021a0fcc12990a303da033486c94110162047c0e78755007a16ac14583a126aa46ea086d2790dba0432404c7cb0fa2275236ecf6716f6182c7a1892f07d207b40af90851056501c307928715d2202485c86dd251e266c4be850522194a3e284899f221a260a943c3e928520f1c06a913d001e1fb4b0d4ae98c160fa40f6815f285206e408f91ed227a43f4b0d85ab258120263f095ce821b04344d684c9840a24ba184cb3115d104369fd838d24f2))) (q (ReplayFast.packedGroup 6 0x1bd43f08c4b1f22517c6a490f900be38342ba50f98c5a15d434792d5268d3526a2f86d11a92482c05a8429247a4b1c87c4f918a2618b4609849324e633ec006805d28623ee20b4c6090eca4c7c0b48f9d001a3e420b4c7650c1246741a2816924e547b6289841523da1f843dd85130da2304c24784890926492c67d827d247a51d487c4c138a26179c31686d111864efc13e917d18264b5496851ed881a105430490b9233a1224249924b23da09f467d52738926549c67d4b73a8be1eec0ad8b728e9b1dec3a6523fa80a1a6a8f6c5750ae24cdc07d49618a3e25828f3c4450d0215d28d2c5a524e545c62d385a50ae14316304931e9fcb126c24b865723a93f5e79095231e593f5632b88ea9f9b406cadd46a38c6e1a8a7c8d45f0f7635242ba4f5d8a4a1daa791c51f1d16366c03f425584aa4502745c035006215126cdc05d00c24d7a6cbc5c90b96295a6c9d267263a0d126c2c8750a8d35de0d88a67093135960008d651b1608e47e64d65848657d267eccfd1b0a359411b8d770a6236026b2cd6f0a6235926c2c243047a3e042988f7499fb3e4467e82391b2533f67ea85311f9133eea208cfb047e4e0a67dcf0f046e3c8a4dec9bd1b0a365c1208fd697db00045f68245183b08dc7f24beda01a08ec7e64b1fac062c7c6cb4bbd9eaa3cb411f8f2082e705cc69181951a992a263198a88930b16ec4c24bb99e5a354c11e8f20904f06ec4134b1f83263a2a57ac5c90b8e283a51fc05d284d265628f8bec930b16e4a7683a0921700741dd827119f9237e4ca8985139225944a68851192522561d883af147d03d616180f52a051b3e23f84731b350b8e39482e280cb0194235c7d71359107e3eb87d115b9019603289ac85ff57bc17f9120862703249b94213977a420206dc5e31839031624a80350935019606d846b021a01947b593e10aed0196086806508d6036c0628c2b1852224c57a8c1b0dbe084c67d90e51216007c20f88132b86274c4cf894b12c649741d4831324c1084e25582530782084c36786c7051602bc78c8457185630a42a782a70546559c79484471ea6479c44a910517723d1411791a511bd1b1e1e090c481b7036c30787e881b7036c032810d163d036e062846b0c1e26c406d860f0d8e4d3a6a4c16902c2198a60dc60f0a0a53a2235c60f021a11ac3f48c018dea15dc7b54b79823a528a235c41f15ea03144d88b79159604342354b7993623e6c30787eb0da218b4a5d873901f6035cab181050cc6084405a842900f655ba20fc0c515ea2de425582d1021a0984ac4934f268a458c212841f29452de657a80c516eb183c3f586d129764d3a5b6c353133d2d9e4b1908713a52bd608688a515ea0194086860f0fd226c458fc50512962b9c4b14af5a69e0314086860f114a1b1e28f87eb0fd21ceca5d85e30c121b1c36685430a8e2f7c986856f1c0e4c5a452c60f110f144c2828f5c8c9f10d43308c0081f71ebc07d45958e7a4c82280c51f0ade01ac932441f85fe3d143278f1885ef0bdc5fe40db87e6094c0dc83c10ef64b3c6729161019e03347bc80db016a0a2c15486d1163d057e2f3959281f7312c5ef40c5935a04344c983a502be229406288cd11a620cc403907d144e03c44cf888712c625fc1a59424818b140403295df15ea264c0af860f114a17c428f810d16ce186427d80c513a20f242f189c122c6109435586d116da1cc483c86091a92107a062c5f1021a2d9c1d2852d08ae153c353895d07aa31542ca88b308060f542f8887b10fa425c419889b03c241f406280fb008d057e4c9850115ea147c032810d0c1e06e430588a516ea1de41e485e302be17045b68b79119a234c419880720fa2f54513935501e24db404c8547281a05544ce923f09521cc4242868d04ae1dac91081ac96f317c4aef810d16ce27025bac8a513262bd428f80652bbe14040868b791196233446991111066201c83e8bd5144e4d54078936d0186528c4ce843f178e2dd44e14bc78be2128427e84f296f317c40868b6713a22dd635389c0914b01944a5415f8ef22bd428f81b90c16178c2e0849f0792019408692cf02be030c4ce843f0a0a229257ac10d00ca264c4a5936f2bbe04348404aa598a634220afd2cf0c16147c0dc877b0b82026460d83f724fa326c0af8bc722e2339220fc41f0c7d1a9e8b186a7294514064d68aa50a0226da552c0652bbe04345528b7913252a964b18993021a01944a5860f0c162bd41e491ed02aa558c28f85e3154a49946b5868d259e4e7ca708b74a6df233441985d1138d47b6086860f0a2a47b257ad5df0be2186446688d310662bd44038bd50a3e289c9aa8d6b26db501c4915355a73e267a950d2a114f94d0e2b9856f02b2208a98dc5b72b214be62f995649ad705543058d6b247d47b6a03936c9f13172c2e38a469edf10b424c4bd1806a445a57ac833213a4a3c4a689c90ba226524c7c14f02b233248f694f6925706eca424929806a00fc0d44751926a25544af94e712c9198e98d80af003117963a88945125203d44c740ff9f864e041454065878e0194304937b0cc6147c2f28b3119ea2f5c08b8e6517a2075c0558cc924ca15c407f8447035a3dbc1b5466380ca4dec33187f10eca183c3f592f92ac511ae4b189ad13a211ac4c146638c1e01949bd8663210a144cab1892b15ea3dbc006844700f2) (q (ReplayFast.packedGroup 6 0x30f6602896c976717d42e386191196425c8d98d0f152a22bc4e88e0d2baa24f2540c61315012bbe1eb948295032a046a443d98dc20f62540c963119642449c389d294c70fb48f24a4b926a028c4a8485f900e301241bc3d714fd20ae3eb8a8d15de28f2404c3d129051f1e1b98f3708cb0d7491a43d9818630f2181c6e508c9099e1ec885e8443099c10e822124da0c0c304877f9e864d3a309c1fb12c5088611089c08b4724ac00c459b849a0f7c25086e5265508864c18267043a08841818f6724d9143e100894a86070c6c1334221843a0c0c41580c3280e0194404859b134625d454083d9049a088447e43038606288418189e306061f1c93c430384ce07ec53f826703f6143c03283028b37030c63c430394fa07ec52e877f1191099e4c183030f860874133859d0b86166c2e385c90c26168c3d18609187633fc52586df14c62ecc53945a384ce171c0328a97043a3e2453185c70b462c0a133c21d04ce0c0c3048cdd10d9099e13389d28c932f04051947084cf099c4e045a38c9229c2133c3030f46087413385a31ece20223d6c3e10eee54e22d1d0c912c5099e49783030f461f0c10e880900ca25c44a583bf210609345e081b3106220dc41d90972122444442d826712c6182c2f98777094213f42d185170f59099e4a583b32682267c1f2841706c2099c10689929c1b17ac67f4b018b922c02531c60b14c5292e2e585c32b0633fc5254a639ece3d0caa9430393823e9c10e830300ca343c4e888af0bda17d49a789631e86298a687c06512e12a064ea88c912e9298e4b889d10e5a252a530cc7913a51ace35984a894bf1af43608a5e860713f41814a2f929e028c4ba43039a1e298410e8d0f00ca171c7b38a2f0be618644c18303119528be517894f15e225d2517ca2f15de2a02530c5c70be21864465909114c6383453093c3154538362e388f5219a29fa359c6b3074131f62f18c7c94c71b949688a629a9317c45b54a638dc2298a687c21d0c12337667c934e993b1f14aa047cf8f9e4be2645c7c323a531e61f090d698e30f5c79347d18f9a4222229c1fd08a511963e884648def1f3437b49cb878a272a192c1f906491f563ea8c9c95631dec7cb41298f9a04a24ddc7d315611eee3e989ba86570cac3dd4c3d89fa482a0b9cc7902e503d61d780f498270bec9934c0d823646fa601c5f1212509de1ca8276951f0f945474bd98a9e2f62600c4251e991ed634387b495b7107c56d4bbd80ca27325dcc4851a1d2e3e02d88da8e8f19843a34b73874e31c25b3c3d51805235e2f988d695cf1f4c5c74a8383ee2b9a098c3cb0261079e0fe81e6948701944b7498786aa261a4e4c4fd15a50ff61ad83a507f926ee35e950886270f7c18949b98b1229324c7c3d32905261e1d494d88f5b0f8437487ad09e21d2c9c448dfa82207aa12ec4a704b9087603282ba8073087401e8039140d22560179300821b28ac44a8a8280cb019415a810c914b182498f87651c191e6e5bf8976845f261c0648966839f258c0b4c0c91305050661e8982821b01941dd810d02d22dec0e792ab028208bc5c687bb2bbe035c37a931713722b2c4048cdd1e5108be0a08065077605a40e792ab16f604344dd80d70dea4c5c4dc8acb101238847b5828f0f763ca20a0c1cf00ca05a41dd810d0ef618241f587bd0f7e05049e5875b0cee322c31a8257260a08bc67c87450f3508be9e592ab10da3e44117801104363c623a8c1a318c1073e086806502d22dec3e18b6700ca05a45bd80d7021a18243ed875116e6229446f81cf1a91237e1f5860f0a2614144ad94190d361964215865515223f5c0d285488ea301943ed83eb0c1205a45bd80d7077604344528b731392421452194190d3619643298751233a01e403d848b0cc6263ca2947518fb61f0c1b3875111be423c4c14a43821a01940b48b7b0c121f6c4528b7313920fac3bd80d7077610549df8cfb04e209f403c807b233e198c6648827035527263ed83eb0c1e144c28289c112b6506434d86530cae19547ab8f590d7a27224adc4151779229630786a10a0a14544ad86971ea905a60b4810d114a209460048a5a69e05a4032810d0ef618241f587bf19f2322c43686af1852352c452497b87ca290a0a0c6090fe20502195d45f26520cac2ba48258f96274a345c035087905a60b4868b0c1e1f849a7851f0bc620947459188904b183c3f085e300ca10541dd810d104a48e413f94bb0f4203648a5940c904b183c3f08065021a2094944882b0caa3e3c31695df13711a2ea2f80650c1242e498f87650d1644dc2ba41698c1e4cb43f0934f0bc6147c0868065082a4b1c5dc92cd1d1620ac0b4807d1b3616c44bd8c0d18c525ee28289c10b8e25ea5dcc10d0c1e304c2828bb89377577c84289baa65b4d3c03283eb0c1204343078415258e46749668d9b02d2549c2828fd6a58f1a8404293bea41b483499649b98a0a25ee98b88f5258d256e4bd895b211e26e298bc95325a32df44c352c792ce43344e252739f1e1a62907c50913891f1e50f87c714413d767ae8574a3cf479c34d4a919522354a905c5f126b947b63e88a1ea1f30f943be4f91a79630a49074043834606840218cc899171bd464593ea9c1b0ac41a241cf8a3e528c08d810b0342073c3314d49a946046c085910d0026198a0b4c513081a105441591ed02d2) (ReplayFast.packedGroup 6 0x218a530c7d527ba4a049ee95df2b2e17c437747d58faa29826deca81125d29861fd82ba90c701949ee89cd0bde577c4a583a90ddf141443146c3918e285a20fc3fb083e1bbc36187d51d864ef485d91b70156169418b949103d6030c53089c08fab0194abf46c387f6107c3ea8ec3277a027c36147d587a62744497820515021f54394934f2b12458cabf46c393a225c436189c08ddf4a044e883fb083e0f4c3b18bbd00ca1bbcabf476393a2300c4b846ef8bde0eacaef860f08061f548d5887d0e5216044a58e31136e1bbc3b189c0834f04549de8bf5016202ac2d2831703d6533c0d34db1840a248257ec3d515f90abe0dc877b07ee030458992cf055e49f2309c3df26cd098e2eb87750c2619ac131944e9b4f17847384d9da53218cc8754d918482388a438c14d10e1363e5cb9149038d36063848f2e95fb07e457e4d6f89ba45cc2178eae9a1334246b78fbb04823e026bfc38524e9355e1c280ee9a4700440068174855f0abca964d099a1208ec1238d809a133fac11c8dbc98fb31f46848245046e3f9a684cfb7047e3df263ed0131f1a08ec7e84be997d231f411f82491afd31f67f3823d1b711b3e63e86cf20c131f6236847908f6367261ccd57032639b25f4d0131b1e09047e84b839cba061c69144679b62119c6d34aff807e10e255bc06b02d92a961a1833e84bf16b42da8be904bd049e00681268d9b1b3439b8f4091bf175462a48ab835e0be40d448a987c622a2439c069035d2196550827882170b2c085936a832f182c46f41818c864a4a0bfc17f032e06046a1417f9b2205fc76d484786c20b14ace869b25121a045a547f59f1e475209ec3e3027a1d3c90395128f670ecc9e4479da88e4fcca69479997064b3a399c7330f3a1b14365873118a630ba3c6c73b22c51ce61e28c388e6730dc3ce87990e6e1bb4617415f82be1b143658aa517be1ccc703415f8bce56bc61b815f0e721bb4684475d8e6e4c8238cc6ab0bce1de437586ed156e314caa191af0a4235a43d9817b0a960e5c26946318bce2adc12d875c80ef115c03b42ad87420ab41a44269849a263c43f826880730f2c2f593a100710de600c912518f90a5625090c883934e2c0e4429387de2bfa128c7770a3221cca89424f87ae546a111c1f504450896161834d2a31088e30083a90f9a1b8493041e3a3ce1a82070c6e509fe128435e85d30eea06d42ff83df18420a5445388ab06f2093c128889f213a1fd44238865097612d43c681e30526009c326871901c2088c11286309cb70b1472d51d3813e4ef289bc0c923c1446e08481190031435e2f590bb272e4e6c8378b8a8c4b17743ef8624985b03c499f421184220062361c6c3185a2322865c24d215f18048574c2d985a241262cc4a10dc23162864c5f727cd42e63718af891531b8c25084ff115142be37480c90c5522a606488a88b3713fc2ff859aa14b17642a34bbf876e2efa849c38704b2331a844c5d50d82028c5e09325097519561e486cd0caa1e82830d02b08ea36c24fecbd913f93f5e12983ed214927de37286e113ed30263d28c089f4f12743418496996b432c65a402581be00927cbc1b7078e33925e9c3d517a53e4629188389ed704cc73d476f8ba61eea36bccad294a1dbc38d87232bd20e8413a86d69ecf1afc26c8f57a45a2e5a7a6d5a9297e05b27a1c5e30e7651e2794c7cb14b13c9e2c18bbc9e3304dc4b14e7da206075a710c72901e91d663ac9576982b144c60a4dd18c1a0fdc88d92ce9a1f0d8470b4cdd856a035a4e5c2c50246272c62b431389fa0c4a652c2b5135931e65ea894a98e71a1c4934c7184b2298a5e4c74f133d0b4e16995069767209c0964adb96662d2c5c98069243a5262545c30913992a061848e08934b566455f4809a82a48649ec4649965229a2309c87b2905143e370925c87b31fac3f8437d87aa3292184c051138108863eb8a0280a3088430980510f8652cc412405180a224ba0b2c6c106f9014627e80510612184c78b816486ab469c84040518c2601940288649280e0f641aa43098c1e014432483fb061101460b286130442183c967850f1e2e01443bfc2a9169d143e309860b0c1e019428986d9183241843f5877f0a1d19260b286130c92202485789ac901301945e446498c1e144c03280bf210637421ecc5f116d623344698833100e2f044048a3886ab28a454585f116d60ea4324416589fa059403285c71502274c10285f30c32234c4038971074e31c41aa899e85570e9c1d2896882cb184c11082ab2552003c1f9860b03da143c3bf858d2aaa05944d242ab8a0a184c5d982ab1ece171c4d785f30c32232c84891111cfa0f649cf42ab9766184c2e382210556171c4e985f30c3223344198bc112950aae3bc806512da25d42f9861911962334848883315b60aaca69896a855706e49cf8167151e0aac4724c438a2641825e4c6d90c1e286660c8a189767183c3f08c7295b724dc5e489689503501c309464991a60f441aa8c4286fb0e9caa2837d0c91184e309892e8f7b27b45e089da8c27184c3de482b8f9629fa3deca810f860194110860f176618241fa93e10f7a1bac3768c7915b604c44154c7995022ecc30785130a0a0194687886d1c1a02fc6e880a3129530f63e58a9e97672094540c61312c614142fa85c70c32234c4038a8100ca2ecc61e8af71359)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1424508420785de1b0c54091ed15ea1dcc4f086f3119a4274465909713ba307c46483610f7a0f0c0db82c506120b44064820704b209dc42389812a9e3f3488187f7174e01ac2bd84990f4e28123dec6c305de2a048f68af50ee6278437988cd213a20cc3de88ae919327ec4f388c913fd27764ef89e5119227724f0ca810612278450489eb143617d463d46f38bde4e12361c2ef0de60c243e186c293732e7450b46f38de60bbc54083090ee626e44f889e31f762a641ea89db2a8a28324dcc2ef173a0c2450b46f385de0c2437982c506c23d0c50b46f395162a0437987db13711bce18486c285df0bbc43682ef05a203243e188c7142e057c37947a5a4821e949ab4981858a0ee456d42f98dda1d845cd42ef85a203249a782f907ea0bbc4b989cd2a4a147c37585951a050bbe16880c905f20fd49a7860f2afe147c0af8609024a16543f58219283e1054177808524710bbe1dc851f0b2a049430483f50ef60bbc8b1873518a62e6c3b08ce3285a302c60b8d9b13011e3665686d485f34d3c3c68973139a306c8b194a305fa0be49e882be8fcb476ca97478da69e183c3f287e1082a3d0c162878d139a160c4dc478d8c1e1f843c685150a0a02143508f2d1eaa09246a949d79f6e4efa3d2c68f0ae912ee35e84ba8e83172c2e389d68e7f30243d287410e7d27c6540830920c228044ec816513d5218e540886313e122be4f48a0f118a275a431ca81142222bc43149c380d245ea4ded59d1bb11e9e2c087a6937327f451047e596de1f92118c9bd1e1608c24bdc3b30b960712471d09d1066577c4718f628ee71dcc4b9c54f2afd238e57d95c712e51d3628f81b90bc21d342518e2285630ac49628cd0913b26e44ed48519eba15c2415c06b04cd205e12c919e8ee70b4406489cd06124aa49a781258a3e04922cdc6370c661dca126c8cb212e09344f145878b0e13ec2a78a1f21fe276a2c3c5ef0c32172450f424d983e248a10ec3b912f507ee00e91a129310326497858300a3273410e8983034e07ec064824d03ee0f7c255805100ca166c40b93dd0b0d205e79489371c0e253a2cdc94b095601441b38baf0b0f4ef404f80650b0e238c4b8458780ca166c4b9424d895601441b38065049a205c5d7858712ca24d45a6890512a2216c3d9481790561424ae189511612259a126c4ab00a24ef404f93dd00ca41d2064c21d03f6260c12680c900ca21b440b84ab00a24f747948c3d10a22f0240bc4ab00a21f2e3e1889c849b07ec4c181a7049a019449a8af112a109360fd84ab00a24f745de84ab0db2183c27e8a1883f708744c18e7103f609340fb88170f864f2c1f587cb1d863ca240bc1f7102e290c52393dd1385290e76181f700ca253c8658936902f07dc1b38baf102e270e4e189431486474c471481786ce2ebc0fb8ec300ca0c0a126c21d049a03223e5c7cb138909364e088250c12205c43640c983f639c44c18b7f0192084cac180db2b2903260d38983043a39c40fd8b7f0c1e09345288a4f16f21f8406b85050a2a032472a4b898d7e2be2528c21d1ce207ec4c18b7f049a036c5288212849b260c0d38609102e1dec30780d7149e147c2f0811d16f2151c12691210a0a1454251853d02d22e62527ca4f04252dfe0328ec327ba1b643078505143107ee0fd8e708de71f2c976424d8a3e18242ca8bdf0de62e6a0fdc21d1306069c0328b8916fe07ec48e8933049a1f2c8574b7f96fe2e244124b7f97122dfc30780d70fc242325bfcb890612183c06b8b7f0f1a141428a80c91c352dfe5bf92ec97130194184860f0c12205c5c481fb051a247485c893097130c24304934f07d61dec1dc80650c1e035c0648b891a9633ac177850525ad0bbea5182ef22c542e688c809f11c541d64b2895111c7093447184d8a0c32a0450450398b8e0c4a528c5cb0b8a2dfc5284e71834e258a4f0ca8113c131ee28488ae95071afc1da90b881c303240704a019502280210ec21d139900960278025038923e61b1815b0ece0d1434885748e4b14245414343868623920d3c1a71305107e31d94d6834f069c4c9431f8e4a0b3a133cfef25c2316a0d3cc7b1ce218341fb89b104ce107c1b393cb259e2ebc0d387c3227a326c04c860f13a2252c1db85050dca0c7c47c86b7138253c471842679ce231ec20f83f727964b3c0618799226a18348a2826692d716044db42678f860c0c4b5897104ce27427f5cafb28ce027c8e04c7b883e39c430683f70ef606e4967927d1ba2326c547809918f60c246a5934e8607253418189369fa30c0c48e496b93420c0c4b5450b8a16583a20fc41f13593eee2c18a029f6f3c2c4614f8d95ae16045684e719ce2107c4d689d307d24f2c30787e107c22dec3078b590d6e52ec7184f818af629327b4c74f147139c620f8e71135a3da44974f7d88c60c227b4ca810772252c5ce8463142d3d8e4a684d9126d118e2f484631ec607522a8c4a1281e15442784ceb8b7a33aa738c8250b96274c9488915114649448404e6d939a27449a786a72b1139763a787cf8a121f3a711c431085e3da2377c5f10752080c2e586ee8de71bcc344856e9c0f17cc37186c1277513962728c9e94c31b9483a47398bce1b4439c4a23840656c2431ca811445107e20f89828fab182c1e5877903722f3c6a586ab2071107e4c987d7083e1f549ee8a612502) (ReplayFast.packedGroup 6 0x33e07980cf171a02f415d41e9874a422a067c0f3040e0ae48588153021650040f480cf0625081e4cf82b9004a252c1868207132603cc4b58425040626b41f4860f09ca0dfc29783810fc114be2a7830d0eda14bc5da89d30e9e3f1c10689708a5f153c186876d13a61d3c1a7901e8703080c4d683e9036606e40128779077e274c3bb83dd1652243c1d0824b13260b0c1d7838086ff0dfc550912089cb10942f08c5f1f6a150a0e2d10103890f7e25287790372428c89e809724d653c21d9d12529410c4e00785af1b4d0c0e777855920810ac61818a2c84d717bc2a84143869e050a127c3a5049d03ce07989b12ac103ce4e389d30562069c13680f304d620a49ff83b28563204c1d9426b84d603cc05e81a713a609b64c1928713a109ae07980bd13a615ec4e68b7b27fe030c13585f312f23e0c4b6426b81e6274c2bd89cd27f60f3c9ff950d21da02b418b93d9020e02cc05e81a7074a019ca8b857506961d2c4418890817b543405e814b22260c5a05ec3f303d207b408380bd0b5e355a079c9c7076609b44a580f304d6069c2e8883310fa1eec4c1426b92960ecc13592cf01e60ac2164c025150d0ac60aa82970ba220cc43e8a2706ea0d2c452899e84d7271c135857b139a09b65bd89ac84d709ac07989d307ae17cc2e2826d14450a5e012899284db0f5c2f98777075206cc2e28cd7080614bc43d88bf21221392135c26b127e2dec14b426b84d603cc4a78937215224e2135c813052d093e1a6824e84d34e6447e41159ed22962079c9c701e626c41d940f39296271c10181b3004a15ec4e6940716f6204c4cc811512da262c4bc87ad121e4a42012c0250c2203ca105c11900f606c2079c0f3057d04564a78203135d03ce105811501e60ee47be89b884170094079926c822b009418d80f387720d9c08a80f307d250ec16881a721de4fec3c0860f0fc2183496795e505620aa462d8407195a23ac36a8cad12e204643c086bf041642cc0198c7c8417442c183924d17d104561b380f307d24fec4e68115175e274208ac3670c1e09a42bd87f7138d03ce4b1802503fa26b40ec80f306360092079c0f305922e744e340f386ce0b2472d82c91d860454b0d94bf013e0c4c0798c190db206dc29683eb06ce1dec1ef8971076a1e2c482885b04d6082c13683072abe0ee412583a1249e08cca548c7c87bf03cc4e843138626480c012431381e60c4a1d9c57b13990c4e01281d90636183c13442c9842e0092134c36707721f849e8410387d62ebc3ed836728a22082079c025059200949ee821680a31b843894025804a0b440798e70804b09a40288d97004901463d381030191009616880f300a209a44c180c90f4e05dc1d982d101e601442c0826913060f7c06487a7023a14b42f78177004a2a4c3948c5f06262a5a012ca9d14520edc012888e8767252c1ef852d0bde0ecc4e88025118909a616880f313060f7c3d3805101921ceca5d84db0d6e218c0818581115e1d644c7826910f6082c84b9303183e0d2c51c8ac316ba4afc56247598192136c2a78f8d157e4afc3ac8c1e915f0b4407980510b0203243d3810310c62a345148a93257e1c9454b486381920d9c3d387f78e76047486f47bb931e25c23d3c2d101e638a4028472f87ba3162012c8fd120e425c40281df212e00940f045c3983e268213bc27703bd093659289d28463172c200415f984e234a079c0c904621d8c0af811d118e52ec39d958701e60c1a0afc763049a032430793dd2bbe258c4b885f51c62252c54a89c102be10065be89d2878b307c4cf42979f02294a118c0c904620d9c4d682970bea03242e193dd04620d2c1ea8971074e0f1420045c3819208c41b18367069609343d3811521763b0c0d485c30266258c39785f52a962d9a3d3c297019208c41b3834b135a17d4515958b078b2d9c43e8133106606a407887a6852f09344b14231849a03243078297035e06c4084811904621f843bc83c505f21eec0ac89d7046618cc3428d05247108c606481b1023242cc0d78d5f1e6e08c443182490fed218e0ad9560852f0a5c5d782be85f30b14a1f87bd22350a5e06481b10232042485981af049a0afc1dc829707ea1eec30482f902b208cc8ce47bb82ea1eec0348fb6852f0324162943f0ef61ef488d82c5077251f41f6954f221e45bc14b863d21f20a8c2da960a8fef270c7b247bd837a31c23ddd239277e01a40ba823300223e8a3d3d07d1295093612682be8ee71cfc47d4741817e4502379c7eb16251b0e12c911a849b03241b390ef01922dec1f983b90372093430695e5259e0aa414d82a118b6249c3408011001e03249e583670c1e14144ad919d148a1452126c0c916f608864e68207933e2f644e940c985a2032410382ef049a0ad4110424d85a20324103860f0d86093415a92111126141460a424d85de081c5de87730d8601944dc8741049a1bca361c20700ca0b44064860f0d8648443dd88931852081c30787a68f770bbc103877300ca05bc3dd91c51d791eee10386c316e91e9e3f58e63142d1b0e10382d1056a0322177cf27040d09de84c8af6840f1dcc17786c3150247b457a89e10de62334469909d100e2774103892515ee27bc3dd89e8840f0bbc3618a8123da2bd43b989e10de6233484e88cb212e277460f88c9058a0b4406483ed0bde0d8492c820710c6)) (q (ReplayFast.packedGroup 6 0xebc46694e311a514be0aa81a88a3b1ebc2b9451b8b920e9455c450b8dc6050e1618142859f0b3c6d344fd8f8a2a0a17cc36305f103de0f980f689db31d45c144e58772211a265c54f13490df60fc837c846358f4118410f874a043a231c7d70ddd114e1de8f7c880f00748d0440183fe261a1e2c77f259d0e063eb8452863f0ef4231425f8712097a177c1bb1fad0b860bb82ee81db03b418f42c989562a0215bc1771501096e26589b2849b45b40964231872a477210bc1bb23fd081e346935a81e717f433c40c790664274126403992e214bc10b81f7046200e44e8872d138100e601c82310a5e085c0fb85cb0bea031c5c6860f0a26141430c88cb119a424441995c7270e081c3ed80f28463096c1188039084a14bc10b81f70b9617d40638b8d004a141430c88cd1066238c4bd809f01e20b546be8c5e84b7085c29780390bc207dc2e580c716fa515c84089d31306232c67f87db0e66425c1e289cc849b3fac5df4231936e14bc10b81f70bea142c4e88039018e178c1188cff12d62732118c52f042e07dc1184217818e00e45c6894a817b29148558018807325c44e380bd052e1cac01280c70072085c3a1860f0d7e093436c85051439093688c809f1ecd02f64e88039804a031ca0e8217017a258c2e2860f049a00e4200424da1da4f642f587db175e3f4c9cd81a5280a31fc6378fad093900e60638217004a50744c980390c1e38c430a820d0002144c9ec810721da505405680b309a244340828f4106ca536a10bc52f052e085c4a585c5192620cc466908083c325940fb894c83af25540fb893a835b29fc3248a78818f031c4d6415f875a083417040c7818e06b40fe815f1a920e941ea81fd2351057e0af82c8818f057c0638a96835b13940afc52f03fa057c0d683d503fa520a0d6c881114635220afc0c71381043e1e895dc818f26b44b880c7070217a4012815f022e043c3048f6d15624594a51851f17ae075c911838326861f02087c15f0a5e0f542a88381004a07844e6811712d62bdc4e88993021e317c7c9887d056e281c394885710d2267c04f80b302ae06b41a5820d16c5057e297855102be271c2e29080818f14bc2a880c707aa07862e48cb2818f14bc1ea83a70aa20e04063824d1b8a045c4e9851f22ca0f542fa90972122235c5b881e1193e15ac06186df2946499c4e88141140e096c33e91af27a6112c059424d8aa214bc4e683d5074e274c6e290972122101a063c52f0aa255842a78177018e2bdc43d89c70ba213f44e940c7874e232c12689d3138e17d41ea909703c2424464f84ed112219cc0da8777018e226c2e288bf0a3a146c41745d18b8a41fa170c34f05c115464d680bd0db9152e82a902b096637e2085c14d021506360c689b6870326b405e93f507023314297c0bd12c50e0605e93f5070224dc1d383d50bea1414aef91aa89fb425c8488eba859f06f416744e5817a2972203ce5129790f7e99991490f650f362828ab887670fc41a44381817a28921bfc69714d9043609781bb11fd03ce05f810c817b033c15f80bd01e62e343cc860f0a26141436c80bf1832420c6fd410da10637fa05ec0cf021a49f40a5860d07ee50a496791350f322dec07980bd0ef606e4012860f10560b3c2db837f2bca489ca788d9d18b6101c3c6437f8a4216dc08d84310a9253446be923d07025172086c0f3019e18341fb80bd004a183c086837f259d02f69f480bd22790b5691e9120821b0ecc06782d5004a04341e6927d07ee1dec0dc920522390ece06782d5004a04341e680f307ee1dec1d9927c879f10c44fc43b38372054c0a89205195a0e849128259224a46fc18b4381805e547a16ac10d05a90c4e0a994d485ab033c589860f0fd50436067927d019e04347f780f3004a183c0a99205294a32b416a85e107ee18343bd81b9218e326c63b868707be030216ac14b02a20fdc306877b0372183caf2811b08620b3c2a485b70a4246bc629941901821e3ca789591005e3dbc28a410d819e03cc012860f02190b3e2f085c1094a369a131c6ed0dd61c648d783850a9235a42178c52821b2c4c62d83f70c1a49f489a814b021a326c83382cf07bd04365898c5b0bc2579437686eb023610c48d7871918be152c3c985152635033e06783b3070203cc06789cd15820c4c012810d0c160554932874b13a60f3c9ba89c907ae2244487909109fa25bc4c689430366080c35882d504c50f3e1c080f3019e2734305815524ca1d2c28f8571087e274c2f993ff01864fec40983cf0f52244c40184f90dd22f1c4be431381e6033c4e6838106250ece5bd89cc870303cc06780250c1e27349ff837f86fe0de428f860b02aa15c46b5806701aa458c25280911afa53c21bfc51f0c1605542b883f3188235ac03380cd07650de628f860b02aa15c4932868d03721de46a584a3235e458caf78d6b09a6518c1c1817a8627182c0aa92650a3e15c40dc87790bc62c5c189939f021635ac033809906f10c4e305815524ca06e428f85710bc61de458b868d0ed618f4254809927fd0c36161834d18b9033e18680f3171a183c9cb87e7019e0c4c079939718321b645c6860f06fe1424621437f934e0f5c5ac431381e64e5c60c8b8d0c1e1f9c36c920f18850c3606780bf129625c406785051382183c28980a30d8237ec32191390aee37f2103ca2f1389) (q (ReplayFast.packedGroup 6 0x425c403899f183e5682189cf8904250c263f586f3018232b4486421187820d8c3de82f9058a385ca1f8210859b040c0af8aaa855f057c4c9428d82be39c44c183810401031e4668425018d0816895803883c3028c842803882bf057c0f0820482bf08140af81031e2e2ba2102c28d020608144d680a31296577c1bb420582be0abc14682b7040a1f54704420582be028c14682b7055e2f3c87680ad0796480400c90850d5608041ad83a512c617d41be8c3316ce267c0618133040a18f2157c28d04020d6c05189c70b8a0d52146c0a304be080416682af02be0c24146860d07921b4431686ab0e62028c4a595df08c642044c188d3186e314c403960b07890c261468103135a3e2405181c7139a084c4698807170d0a3614682cd859a08041d280a312c6577c1e642cd81460b34842825e859b080428281c7139a17bc1d280a312c627041ea85c723550abe0518e29177a097a146cf1702bd0816318822912820b341d941c781460c24032803882bf040c0e3815f040a26b20afc1c702be27442c48313055e271c15b820106b618340db877b05190c4e0e380a3079e08041ad817705a2040c3078312879f071c4e88589076208041ad85f1079e172405182b702ee160c30c8a792aa213eca12887d213a311c58243cf8146469a146c5e10a3e352c252874d0a8a57bc07887291205057e15781c702ee040c307815f051a0d6c05182d106270f641b687eb1e6d0abe70481c6851b028c2c482b7020628f456a858315ae1a9c308415f838e040c051860f02be365c52b858318aa2c441e883d91599071e497828d00ca071c0f08297878e074cab041e182064a120e3c28d13a201944e6857b038e078467a89c6838f071c14689d100ca27340f0c5ef21e627020e3c20103c2028c4e8828d00ca27342bd83b10b92252c4e3829712c618340c688cd0aa220cc84e83d12ba6071c3c58789133e03c404f86b70e52054c08583cf296d06362f785c90146063214bc0a30af60a5a0f0c28d05a20abc30683f703c2080418989d1014627044a5898307a615446a443c5944e267a189c20113a20a3403289cd014615ec2f785c91296260c4e383d30aa206360c68618855f0a3403289cd0af60abc89589c6855f08044e8828d00ca273415780a312c6270481c8982855f028c2bd896312960a5e4e3851b031b160427d818c8403040c4d641e1a1620f1c189415f95ba040e08182b502be028c14b415f82060ad40af82af051a0adc10081e112950abe0af831b014600e403289cd254644ac71441e1a59e17a47b8927c82bf057c08183c503c23c9c3b141e182060ad4235415f85a2078415b815f055e14144b185f513a2583c4b842af856a040a146c0a304bf00e4497415f8fb6040c0518acb02be00e41b78bae842717bc051938483c324bc08180a303af0ad401c41038426069c0f087db04be040c0eb8bcd0571097e1ef821303c20a349b1825e851b07843ed860f0426069c14680a3110d097e051802500722482109c1e10fb60fac12f83bf05a20abc10983df83c20adc3ed8acb05710c768a78d5e842707843ed80a30c1e0f7c109936310521414289803906390f7e0f087db01462b2c01c828d27ae035c282831d923e3952109c21303c21f6c051860f0a0a144c06b8e5528c228b2109c2d103c21f6c1f5825f077e084c157cb4f16261a1c5d7927d259e0abc197920500ca453467492b92bd10ac65de80388427185c2e5898312c6028c109428d83c21f6c051860f159600e4146831c83c327441ef81e1034e0adc2c18bbd139a0c7c1588bd5107625c448484d887bf0f7c79381e087bf07840bb831b0c7a258a0f0c92f03c2069c16883df07760fac89a8313a4fa052c3069429259e06e43bd8dd1291e0e84906917f0625078649783df03c201945c6956083c3260c95181e08c2f07dc4b141e183c2423c4b141e19306078405189652bbe084a1efc0a3007227d41ef80a300723f42235c46b014600e448e446b98060f7e051803912610c76051891f20ed028e051846a846308c433e40a3904a21b418e80a302061f2c06440a381461f0ca5981a6869f0324490431d9326028e051882485bf156c6998ec704823afa164cbc913a5098e72985571c91083602e816c814711ac051886d078a1f0c051886d1ea20adc3068cf905a24abc1068263177a1e644f6830913b627cc50483df1425098e3e180a310da3d441df8b1301821a1c0dc83eb0ef6153c36b420d814621b47a882b7226a24ba051c7c310da028c1068bcd2545083605182b512c6028c3e1886d1596270486689828147185c051415f87d6097c1df85e7187e1ccc36586c51fa61d14617829d0ef9028e43687c312c6028c4a58b8b1c1a1ca44e6863d041a267c4b88c1f107e21a40af420d8f86083449785890592190c4e3420d86ca54c2051c96310da028c4e68cff0bce25c484489c0814718f41d785cb0f86028c4cf897121120b0c1a79549041a0c744e082df138e1d2c07882631645028e2e587c30af625c44e380a30c871ccc4e0463d9306515c4b841d1a46e4bdc0e846158eee1dd458c435d91da1702172c3ad041a0d7417240a3875e028c3608d8e8c23163456842df85be574a1fcc3f910c9174689b913b0c25132e2658ade862f0c5c0f545a19a4624a22b5c5a109e109ae3749291121e244c401826a8aa3) (ReplayFast.packedGroup 6 0x2b944e940cf818e26b406789d10fbe4852067c9ad018e27443ef8bcd21ad031e01289ce8147215c1694065a10a0ae201cd0ed272e2e2c9cd865b0bd606dc30293db280a434c3a281310e3a3e845b040258072009426480c68073009406382031296028c01c8065052d031e063818d014600e465280cf014600e44d683bb034e01944e681530f02040c30787e12556057c4e940cf819e031a0a9c0c702a60636928802482a7031c051803902a6329401281f71ce1054e0518039194a031c4d680cf03ce2744051803913062cfc4878833031a172c31686d102a6028c01c806502be27320a9c3bb075e0b440a9940106ca0a4ca4783951f724824145805b013e07220c6c0a3007201944e689830a0a09ac4e0415f9306142c4cf40cf8c2e0092064c2c507764aac1b28e17035606c448581572885031e4a589ad0192031c0f0957e8193009418d80c7971a0812012c025038e06440f3402583ce071c01285cb160d00960e381e7018e028c01280c9019e094c032818d07e6071410082b502be040c30795df129a24f439c874f0f9e250a0e3c0a3018e009406480cf056a040c1298065031a0fcc0e28355040107161e08c3102a60d8c22f963d286106360f380c7019208040c681e9038a028c06380250192033c15a818d03ce08049f28191157d07160e280a3018e009406782b50c1e040c0e381d70e7225920ebc5cb018e03240c681d703ce08044ab8e5d12b9075e06380a3004a033c15a8958838f028c06380250192033c15a860f031a079c100810327ca071c39c89a0838f079c0c681c5038e031c064820101464f94392899a838f031c064820103ce028c9f28025019e0ad455f818d819e028c063802504a6032415a83c10206183c0c687e7185230ac53141c582be24d40f380a3018e009406480cf056a057c307820102064f940e287390fce48a451d41c582be031c05180c903ce08049f28103038a28d42e38509022a461a0e2c0c7019208042f780a3004a057c06783ed058a0d8c0c6925920e229220c6c77905de0842063c993038a028c0c682e11b7a39b42e5815f0146153c2c18a172aa2287c2f080c70b0d06360eb81c5038e0b840c681f1135a27445e2892e83e3040c05195b7063e07f44e686a713a9063617081c7038a079c0f8818d040107c605189c1062635220c6c9d1062606320e3c205269d07161bb834f019e0f9c15781c7038a25cc10989cd269e07c45ea883510d656244cf8e2122c507c62f989cd0a3e084c2f385cb0ef2033c05183810372182c2e085050946129430c88cd1066574c07889610a8e10c48d781f11ef250445f1868d26bd07161d7810325da0714adb41c782be227414682b1177a071c5298a29075a276c2c68a4114720b0c1a8830910ce0a22158c58313b50abe1bb834f077e1de4157837d05c2084c2f389cd269e1aac28f82b7269e0ac41c0c5cb16fa246a15bc1b902ce182c2e0926509464cf20e3c2b7038e27621bec37712e50abe1bb8103055e4bb4adb83af038b0c7c0fe85f10b96028c4e694a301e214140e2437783ae0d3a1aac4cb1a250d3e17081e7135a0f5c2e585f301461414511431f8206160c5104313814626b41eb855113a10c261ee85f3014642449b442e182be252a157c15f0519075e05181d7019d057e157815f05c2264a0aec3f302ba08ac4a086e706910b968488dda855f028c0af82af07f60b84081860f0fd20b360bb87c6855f26b40af8583139a07840f382af0563160c5de82b702ee028cac4896312e2528c8b1938701e21ca4487886905c90abe166815e8513528ca82916284bf0ad467b41e997b229a20d6d0910359057e49781e9019e028c01c82b5040217bc102815f135a27044e883ab05110816714820083d307a41a7825f0206183c1008e2916de264a0f4c25f03d2081449741e983ce38a410081e91249097e051825f056a033a100c0a30561033e4c182af019e079c1f08201034e028c3748c9f121e20cc63c42af84020abc06782b7063e3822166c589138d033e0f380cf2bbe141447a42af935a08040d381e70be60e943e840cf819e08040f089cd0af624bc5c689c683c32dec22940cf83ce08040f08bbd019d078615781e1125d033e08180a3019e24748548924855f36f41028e28851b040c52c42018402258a102c0a30409084e0e389cc8403028c84381e683fb0adc081893283cf040c4e9415f814633d401c411f955215ca081c1e703fa028c012877b04020fdc0af81a722c2040c9678f79023e4a12100c1e702062ba20fec15f0206028c10081fd042600e46d882cc8427057c0d3908523ae36f2100c93b0406262a0fec15f0206262c0fe895483cf1dec14682af014600941fa916101920844081806504a60f04307831303ce06e4658830883cf0c4c100877b051a0abc051802507ea4584064821102062ef40f3908506aa028caef908083cf17bc051850503ce2dac580821283cf028c46588d3212e201c1ba955703ce170a1aac8cb212e267c60f8962862708043bd828d055e028c01283f522c203241088bbd0bde0c4c8eb85050146577c4cf83d11446252a189c0a3055e009406482010ef60a341fa91610422040c5de806506ee0d541898e632ac10d560518025020603243bd83f522c208441aa4377814600945de908506aa4bec1094355814600945de88cb11a6)))) (q (q (ReplayFast.packedGroup 6 0x4b6c10192cf16ae49f21fcc9a509962b621f0c62719b21882134c2691189071e3e281c687bf159c96e85c087b312f49798bca879f4d5c4398232879b1c0c75b43cb83720a6c9d28f7882c718cc0b14195879606740ca8d20879734dc0c98e5e878b29f435e8a7087670694961431f94be296c35f8a728207306442e831f0d82040a1d6cbdb018d0e8e0bf8f3287031af43e983d50cd50df62ff81de86ef12448ec4357832a0092014c5350052454418b435588e643dc44243518c0a18a4310434f8ab23d2213ccf41079609e48764025804a2f9218fc025137d0c6e0128590862f00942c94315804a165a189c0250b1d0c2601285988413009410442e5897e1d1a171c3e30c02328c487883f165a077c3a58f6a85c3047439d8546846308c48c142c185820b8411d8ed90ab2400a170cfcb0ab23b32169caab0fa62aea160c8491f0d0ade53d8966856307e44aa42af935a0a5e0fc896285271f8c99d87e0851b0244a3542898bbe42ec0f3411f8eca047a136c5ff0ba109ae3b092ee849f180c5d54225997a49f2109c35f06ae266207bc5ff01ed081604c853e8407177c5fa42018fba189a0fed547035107de97a8c2d18d107c62128c630f1e150a0c8c039139a4ffc0c893fa83d31ebc12e8bde819f1ddc06741e780de0afa0e9d38d122e201c44b40adaa1a06a492d80ad19910636267914280df063415a806e838b182428e406f831a45d48428039139a2dec06385df24862c840378510820b1c4c587406f807227340ac8015002604142238079221a035c03741a79dea39640ed8f5e80df4ca4037418d818e06342ef8039139a180c3118b21002a004c8db908524861f8c0d3851106d644320d3c765020a14420c6c039139a031c59083c70bbe46dc84281d31072490c30187fb26b21de40098039139a06dc28884a9020a111c03c820709323e3c63b40398072041e9ef80c6807300e44c940a38c0e2fda01cc0c70bbe028c2a780390f8607141de8b8d07ce4b8c99d90e7031a4aac15a84170e86074404f80f1020e1db40d288190c4e16cc0f38c5109a2133c35081a703d21d3c00489b70e7e4c444e887831a1107a63e28acc834f2c6456781a7153d079e0db9093297e33041d091bb25be439433e41c5807207140ebc9ad039b1f344e941c983921f4c3e28ade83932c640e3c7cd15b9071601c87c31702031a0d3c6bf10b104c635f8b96807300e45c680a3018e0634971809f21ce2f6c15a89d1034e29dc0988a5c834f027c0d389c707c607320d3cb0d02622a7a0c6cb8d0fbe217402282b5242a41ba01cc0c7034e00e40c687810fc626b440d81c4831b00e40d380c7135a063405191f3038b071453f824f14d107164cf822513a500e60d380c70bbe028c2a780390c0a071c08b912b03a64fa491583a3038a075c27d899f12e20d341e886bf26fe07242e98549099e27020ebc1c5038e031c01c85df245613ec9f4809f03a60e8c89581170c0a069c051854f151a1afc0e485490832133c25c8ad283931ca43c3890511c21c4436f95352305071e06386050072069c2ef80a313a226b40e489c70e56267c4b183d123ae071a0e4c9c707aa17ec0da87750ef606dc28c872b0b9e2ec447e88bf093e17040768f97038f267c4b8834d15cd069e063934d034e07240e389ad03ae29fc53b8bb103c30b9447e41d7938e274c1ea81cd8bf62ec447e90910aee1eaa0e4d12b057d071e4d683a5034e031c9a681c7039229fa0e3c9ad034e031c15f80a307da177c1e3840501e2071c1d281c986b204a20e3c25307aa06dc58c8ce906b22ddc160887d10d20b8ca2641a7818e4d344b181a7135a0f540e289710d7e071c9f4809f16ee21fc5cb41c787aa271c1ac89aa838b031c01c89d0834f031c302877b01460fb42ef854f036e0f1c1298b211072421489591b719ca10143be8013002a08a429581cd09523f1431a91830cfa507c10d92bd00b63582098cbb10d7e3d5a081c0251535028e06393df1326028c0638103026106461c18cc082632f6c15d41038a9e028c08180c702622f6c9a686070f020b44590912b236e004c0a8831700ce06440d381c50f922c320e2cac7049e2c320d3c78113a61f2413641918a9e1db43a184b709963bfc2ac9052831b2c641278acc826349f40a583f7259e1dec2ef8607036e44f464d93e9013217049d9917f0a55040e4c180c70146040c3e1881a8207040c06380a3269a153c0c6876d05921bd4098824f133d04c64ea813114c1063678b89d08207028c0638bdb1359028e4b1818d0206028c4e989830f92064489590cb12e106460518103031a274c3e4878104da271a0c6c963018e177c08183fb01461e040c6912b24562e0427d87c3130605a418a8970831b040c06386050bbe0fec05183b10f02057c5d5922b170213ec3e1898319a627020afc9c702a715f44db4103818e028c081895912a62e34873895f12ce17e464b87c52359040e4c180c7014626b48738b8d0bf6040c84289d3138e25c42e784fc82070ec44e98c9d1381028e4e880a31305033e2e688c080731f6401c40a3819e031c4b183cb25b60fec08181530eee17ec0da83cb25b6027c1e983a50f862f844878917100e47440518971210a22a44e04153aa164e6a081d3d907964b6c3bc83fb05a206dc081813117164e6c01c83f882631f644e941038796) (q (ReplayFast.packedGroup 6 0x5240ec90cf0c0a0af43fc881f0eda0ca439240ff8f561f5c3fc87ff1e1a00d406381a3285e47342889269139a211c26781490b5e181415f881f057a00d412982b307060fb428480ff0b3619c2423c7ff285e1eac3eb87f91e1a031c0d181450a22273400a85db099e12fc0a48469108e58849d982bf0b820e245fe48478fae031c3d587f90ffe14442ed862303463c344e6814908d212fc267942f085e211c2e08671071221665fe82be908f10bc71985bb0a72211c1b1876d0f622164643800a90b30afc424c3c117f9211e1b582bf184618b41f887e28fff1ffc3eb86a08fff1fe43eb87ab1e1a1fea3fcc7d7018e180c0d181a50f7a1f9c99a87f9006a1ffca1791cd099e051493480611b364b9c2ba843b2c42149431982bf104a2ff428482bd0fc60e1c50a47f9818e180c3eb87ab0d421fec98e8cb71f56068c3de8a750fce4cd4288923d057a09ac3f187f9106b18b415f47fb8ff63d2422d8f3c905f520423c8f3a904b0f248f48bfc904311b47aa481b9e8a52047b247ff806a18423fdc33129023ce23fbd3350fcf169c0ee931d10791f5e3d587ad0fae1f9a3f5c489090a122c89647e98ab63aca3f3c94b135a1f860a389d28faf1eac0638b950c0a2eac3eb47db8c06189c3118489252d1f5e4d689d117a627023eac5d9281a1f3e3018145090a146c2b847838f06257a21bce8f037e37d2054c035086e176405447cb9f3e116c7cc47c7a066116c82447bd8c06146c4c884b88c8716a432147bbaada497c1b544f98c0613e49af47ab8f561ece30787ad8512031a3d5c0c70346181c0f683f305791dfe0d180c70c0e07b41f9948f23790d3e1a78eb28e4b0acc12982be8d2f4c7465b44579ffe116c804431b88ae0c6a18ac4570629108622b84208627115c189430988ae0c22221c457088511d623a89b68c131a5c4db407380e626da281c503136d11be23789b688f711ec4db45858b0a26da230c461136d117622e89b688b7116c4db447f88fe26da23ec47d136d11e623c89b68a17142c3bf434386c20d0a081c6b7020515f6392857c823f182408f41d387ae074a3d4c25321251ac65fc86b08b2f180c2cb44bb8ba612ea232c17708c9178e3e68aee85c3178c17047a787f6079a388c5e30e211e6682f80c68f2b159c8f543778cae0dda135c60904d51e3637995ae855b0fb415645f9801a4172128c5f904a11b3e4a48ca88beb3c34aed849c8b3f146ca504127802a049a27cc5d90c0639ec28f90a10d1a1514228800d0be911b623689b689eb13e42cf84f48b1b1b3c2c6478b9e5a3604798458b8b1626da180d3390602385cad681748f0f147c2809265029e0b3a3c1c94503ea26a20fbc51b03ed1e069d693c28eff3bac2ad904a8eef06ec2ed85c10c0e476a359c6b30b811d8e24c84670a1a299a2e2c6030b891d664c98123138d19ce2618d4a863f1b64339831f1ba51d3631492428e8f1a44036860308a91d161ad89928e7f06e4157473992b207cc49f416d80ba4de485f816c8e67441c311942f0f291cb60d8819582e624ba0bcc17903120652324c1a90c910d262dd85b7162e15941a447258332060c6a144d18dca1342388c73118991b3e0ce8710893b1b3c24e89b68e3b26dc35086ce8a0f141c4db4719896247da388c1891a79136688b84d908711bce2ee80c68ddf00748aa8fc3097e352a220c441136d1bb6586872b15791bae16489cc8dd347ec06346e78c0e031a371c0a3018d1b768d286d79756031a36ac3f30d9742dc063449b842624ba03ac075136d119e24d84668d8b12bc6f484ad1bd91b0639f89b68d6343f40f346ab878639f2108d161042118963ef93d70c491a9e28f92fc8cf30f5c5b2887b21220d6c3008aaf165a2d9c099874b1cf62732339ca4b12b919866c1855b1a6919260be892e8c8716c4311463d8ab23d3a318cfc32b9118660fa894c8c2f07e40ff89348c2310e4b0f84368c1f29ec4b1446788ce26da305c3f5272117ee03e808500c212522fac8d50cc2498c29e84a308710d0e16283e5068513f62eb84fc8be71ebcac08c528be30ee468742698f8a09a2186c30d139917be93e8063259d17ae04d83a08bd34cc409545e78c6e589a2f0c94919c517469d6938688d31de423445cb86da170a2e4cdc70b8f2e7c01f90a08b8b4b9431145c38e8604ac2f290f11d1116662cc8ed5030e36222ccc189033a34ea2cbcaa7240a4d7a2c9c3c729fd0d5629983548b231b2c46e458fa436163c80c87092029163e90d858f0e06404a2c7c6ff2435163676b81871b1516262c48d1b1c6e08e471645898b12346411d8d168b13091c6c845878b0e3f8411c8f9e8b0f091c1208f768b070004ad995151af5119e233847b08f211846d444698ef6072402b446788ce11fc234903c8b03426c8ea428385060e822becd59030e3ada2bdcf33033a35622a8ceb703123cca28ec19b03063b6a28dc5a71d8914663ff900a8a273a040df8de487e30fc47c5450b8aae156477b450987064a92276c5dd0ca912be7fe900f095e37c20becc7509da064c0be8d308a0b4ad4035940289fb1af45188b4c89b3198445d44d18dc22a8a265c363287905ee9c0843711aa05ea264c5a923dd12e60ee9242896f18141c7825304ae4b2c8dc44738c0a2cea235c51f0a4e04b2231c7dd0fe1117e3018ea288a712247d542038786) (ReplayFast.packedGroup 6 0x180c920818b10791c666dc947f20891b167d3869b093919ae3358d9f290236e2335c47508fe40c22f5c5eb0b8118d63b49030895f12bc38c86c48af70db438f87ef0af512a631a842f0951193e1988d5086770cec817847b1b490cee23684751b6d05862c589c6827b1eac06385db0faa24bc09e87390bb21bcc0b0915f0c9e46545428c19187105863d580c70faa24bc09e873907f61bcc19d861d0fe205840e483948c4f19ac6aa4161818e0cec30e87f10f561f54497813d0e720fec379816103921f5c7a2433b818e04f431387ab0faa24bc19d8739a80e185a09ec0c70bb61f5449785d90f5604f4a03873907ca0ee41b0926f010a105c30e871c827b1f9c06387d5125e176409e47e7818e17642ed836124de0cec10e47d788ea357a19dc7c30d420e520b0c7d5018e17643d586f3058a16b42d285a70fce04fc0b0856f0efe51cc19d87670ebe2faca5486cf294d1f56063815b06c61f9c0d743959036187441783948f7f0d8c16283b911ca553c0d7811924d11dfe2d285a70efd1eae2ef80c68eff47f42b74769a902116c822426790562acc13347338dbe12f44fb472b818e176c5af472584a60fb44498bb28e0312fc29f44e989ce13a472040278c8e009c21043038606156c2ab8ee88ddb1bb42ad85571c211bb672785591c291b4e0b581788d2f3704a408da48ceb36fca408da28cd752046a7463d8c7a390ca408e4a8c7b116c1988e448c2b37041988dae8bf7354422d8d4e8b3751fc23f8e4a8a8b023c017918e8a5314a46fb853588b637d2294c331290237ca01cc039139900ee01d84cf23f1146612c82530171144e391876889f30cc422d90348823304c097440b8fc607246d785571b990fe63fd803f23910f663d7884c87a34a3418a4091812247c495480d4878b180c6a543098a622eb444688b906110ebe06b80d500c658221d1c00d08750e564108f3c830b5734060417f82fe0e8c6ac81851d6d0dfe11b8fe886bb10248e143478cea156428c43379a9a061c756431f803e06640c18d44858717ec24e42bb8c4e031a146c5df00724cd44e64227932627444e0894b138e4e744b842118fb22b2a0dac3ed0421068e289823714a904f62c58ad481fb0eec95540c1a4fa030458992cf0f2a0d72047c1b5018e023c05181a52676068cb048365044e314432180fd097a2f2c1ec9277056a14a405f8a4528f61fca07ec627092612240d283672676068cb04836506963b0407e89631326274c4e6850b0e02267c161813c81fb04ec4c9828d144a29fc5348a7914ee1d3c07e8ea6851b27344e98cdb133d089e20a808e836b031c04780a3034610543ed41ad8aea122425c413b8c4e4cc424785af25b104a62ec87df077e1ccc31340ff8912121476440a3811e031c35080a30c12117c1b381a5034606b43a180a92676264c09d80ff14b21bb458680fd1d3903fe0d180a908be18541b381a5035a1d0c99d960906ca04ec1d887c501fe28945268a39246206d41f18bb1058641ac09488fd08161044a668984827704ec52b41ad8bb2428428f88751cf504ee3a18b0b01fa43c474e40ff88be0d9c1b281a3034a1f1402b80ff0e8604ec56380fd0e563a7209dc1a30f8a0ebc0d980a908be18541b3836507ba0b0c09485a7266a102c2088985049621dc48b94d28253068c30186970ae103fe30185d909f2366c28f94450a8902a625e820108e636642d3883c8147182404780c70146176c2398ec11e1a1a840d1850b1399028e047841501374d4c063408f818e068c047809b237a1dfc8e6409b811e18f405487ab018e068c0d2846906fe305c735809b09f229e41a787e9068e007a04dc37f14ee14d42998f61044e3cf204cc1dd2669023e03d80c7011e028c15e408f811e031c0d181a50f5a1eac054824f00f21f543ed87c301320d2c4ac8935075204a44b3409986962e5493e809a811f18f405487ab0f5a031c0d181a50696273404c81490912121431387c3011e2e5493e860517561d2404dc09b06c628945358a6914fa0f141e8866a81371d0c9508e6f144a29dc07e8a64811f189c3e1851b003e0d2c1f085a50c0e1514047809b06c6501409d8a7681370fe41ba81ad10f5026606381a3013249f49a6876c81331fac41681bb01521eac3d680c7034602643b68989195a52941b58b950c0a2eac369809b01fe0cdc3d8828d072a23ca0ddc1bd03762912146c3c10742313c15e828d0cf903fe1e08605111612dca9d8c730f7d026e05f831e8133273405487ab018e068c1b180ff01320aec99886230bba026a15dc0c70c7a0d8c0d187ab139a0d3c416807b0c0a179c10d82ba81ff0ca41918363105a273403c80a90f56031c0d181a5091e511428d87bb148a166c5ca881f01fe025c338cce9057d166e91592230bb2166a04cc1a30f5618f44e6834f105a031c0d284950c36187471980991912466c15dcea90576156411d8eaa857708ec78f40ff99ce0af204cc363139a02a43d581a30132026e950874301fd02661948323105a02649d982bd05de0afa04cc779034606943dd8a45037a170404c809b056633a415d463d81521eac06381a3034a1a8424584910926146c41e89cd02924b4c47592d506c64d342f38549172a166e95080ff8c7a3ae2054c7ff006a1f5c06381a501fe146c05485db0c4249a40d187ab0fae1fe478680c7139a))) (q (ReplayFast.packedGroup 6 0x1c44a0685c10c7e129c89342c3818e21dc0b781e68567031c43b8059056a0db438f825f0566102c93982c28817031c159887706da1c7c34182c38a2211ba159c0c7078e3cd459884d883df16144e6405980b24f641f6825300b20b0c0f787f521b20aca0f7c0c7058607bc43b805905de0f1c2058b310fda513403585410ee5102e063887710110b0e02c9415018e016443b82b506e60d147d883c70ef206dc12983ed0efa102c39286cd04360b0c4128687056623646b042c3818e06dc02c877910ee0f1c2058725056a0dcc1a28fb1125e11945dd82ef07da094c2918bcd289a150416181e70c3623646cd881f0565102e9ec8059818e0f1c2ef805908090cde28389c0866b0b0412282371da102c65958b2f168501660638059016220e202cd08500b10b3690980c680b3031c43b892f056a0dcc12983ed078e2fc42ef81d5015609f419b8a3f01c648645548b570fda273455b82b3059a23bc02c42cd866a3e5c40f4059818e094c1f682b30a5a0f1c2ef81d501560ad443b892f08ca0dcc0db922b231a0b3430d853f00b2066478d82391e0d01666b18d751b12365402c8d86859b031c8dc81c9081606641664337818e0ad4232887706e606dc12983ed078e1df42ef8345067e0e6416587250fda0cdc33e81e700c2165c95d87b50c450cde06383c70bbe075415a846510ee0dcc5c781e7866e079cafd434395124a4a16cc0d90f721272112c19f2991081e033912881271d0c8c581b7198e1b642888093130a17041cc801d040e15bc24384450902199c4a442078d46081c4a4876b0e4217aa0f3c19900e2067419b41d18cba1a2a079c225259d032e293883c80df032c06380f303a21f8c050815b07ca06bc4bf845300f201ec1a18aa505960ae4037812e83a30d943f140f3818e032c3ee82bc819702840ad80c7057a0d943ed81ae8143028428a80ca814312a43e18057019602840ad934d0c0618740f3808f1b2625fc9af883d006203cc2db8527021a21e403786b1031a144435080b32a2e074430487fb0f96115c16c87c688af115c76c8e3f03b64a820f3c4a9019618743e1805702b606bc1b183650d42079c23e84cb09721442265c1a90c0620f436085b71252043225cc4a902b606a40d7836306ca079c23e95470142208c86288350fc511f60ad84a9019606bc1b286030142147c73295f10b8e2e7c3528511097e1f8c23e8846895312a425ad3a9018d12a60ad84a9018e0a3499a8099035206bc3bf87d50ece551c22844a982b61fdc063438f88fe11d481b40cb8576056c065838f035e1dfc221d243018d0e3e0ad82898f7a031a0bdd00306ee3fda065c15b0196023c6c940cb82b6032c085c4b9018d032e3e1805702b61d9c2b4856308a2004c00686a1093a032c0d4810b09a6135409ecc69018d042e8ca8439095214fa065c0cb199a11fc59e40cb88f611e45a040a1818e02849e684530195028609e80a1019639943f140cb818e04f43e1805702b6032c3a140a1818e0a24301813d02b617743c787910c421444050810b02f60e3c22194051f5620f20bdc03502f5110e293838f247a00bc09785448217056c0d488ab0d42413caa3940508a21b02050c0c7027a180c2ee86210a221f0c02b815b0216147c73d80a126be1cc439b82cf0ece4c74933863f0d320034251821b14de352a1c7c0c7027a1f0c02b815b019722ac06592f0827b031c9d4813d06c621fc3a1413da56e056c3fb40f3827a4cd40ad83631b2604f492185750ebe23e44a3851101e61efc3f140f38b221e32065c15b0c060d8c6c985710b6e15d43fb88f9128e0bf48ef82f906c61bd49b0943111ca0e3c3f186b528110286301836302b604749af8d930995014e4e083b70f8a301c48288e1114223f488890910d7a1dd42ea81b309422ad427f86e10bfa13f486d80f32522308425a88bf0e1e13c4050845d0aba014c065927f088506163ec85dd0ef6181c0dc81848f4f4f7c3d3427787aa09da33bc677057a2f2c37a44ad895a270243fc5dd2669114e922860302b60d94af89265035e1a3422940cd819a39da0b8c05d02e121e63ef828890ef4f7c037482b8afe271a3ccc7dd26ed1ace08186d9001115462fe8cc28a3b14742a845eb8bd61aca136c0c721ce274c063887707c617f4136899f043a1f0c3ef89c113a21af4661426d818e4f7c4978877026a27043cc826d13051e6606392e3013e0f9c3cc882b13a121de1d6896281c3258c4c180e113a121d60fc89ac8c1b1dec30685c090e7119449747698ed20eb415f4769818e0eb45f882bc82e3176403f8f2302e118d63b48635066240921c0c60f1296258c4e089ad0702274232fc65f0d7a25344b281f515b921b67d98a8e90d714c44e345fb8bf611d4a3f8f3890cf347c23a8e4690cb00b42114863959a1f4c55f485b962e4d22426c783259e0f82423c7c30c3a389a417c7d91c5d20ae25d8879156911f61c488ba88ef2bfc29f84718c6612a4009845088df11dc23e847108de363223bcff91b1611dc806447d9b0e11f47fd47c987561f246364821874a2bf240dd4c100d605f23ffc7cd14051fe698381a88fe34d24715930712811fbe7638d3f04723b423f5d3070d811fa671593490f811f9e15e836b07ea460c36184971faa119a361c447230a06a436192c08faf1e3c98747198e320cc423f8daa8e73) (q (ReplayFast.packedGroup 6 0x80436c8a89056a021c1ca807b221a035c1428254872b3eac3ea41d18886132c3f3808f261625fc15981d10a3613dc1ca807b0e724d943f6c60f19f50e5615d87c30c1e0e523f3c1a90362055422182b30de613dc15d841506960e0230cc61912c91b1601f915a838b07141b181a10232069408586a30e1e1b120e2c1a108ae146c1b18367088616b42d581a5038a1f9a3efc2bb0d82121c8b847dd8c42176425a836b0d1a0e6ca7047dba08e51fc6dd47d981420daa143c7d908c20a1a3eccff908b640023eac4d10faa11e4198903e8fab411c230905681e740c42369054818f03cc06340cb8196031a0c2c185018d1e9e3d380c68cef19dc06347cf905e031a276c4ed018d1f1e43c80c68f331e6406347338e66031a3dfc84d018d1ef643b80c68f6b211c063479f9c5e031a0b8c171018d1ce639c80c6872b0e54063478f8fb6031a3c6c7cf018d03fe07f80c6827704ec06341298252031a146c28d018d1dfeaf880c6835b06b406340998132031a3bec83d018d1dde96c80c6878b0f1406340a98152031a239c473018d0ebe1d780c68423084406346258c4a031a3a3c747018d167e2cf80c68ec71d8c063424f849e031a0b6c16d018d07de0fb80c68cf319e406347698eee031a3a6d109018d1d2695980c68e6f429406346438c86031a392c88b018d1c865db80c68b8b171406346118c22031a27bc4f7018d17262e480c68bd317a4063471fa186031a231c463018d117e22f80c68e232fbc063470f8e9a031a25bc4b7018d146e28d80c686a30d4406344c98992031a366d331018d0f861f080c68d834cd406342038406031a171c2e3018d080610080c68d6b439c063469997e2031a345cc8b018d195640c80c68c532d8406346239d46031a310ce7b018d187e60080c683830704063461d9c4a031a30dccab018d182e5ff80c68c0f2fec06346059796031a301caa7018d17ae5b480c68bbf2b8c06345dd9786031a2edcc51018d17665cf80c685b70b6c06345d5a142031a2e3d33b018d16f6b0480c6808b01140634597ac42031a2c8d5eb018d15e65c880c68ad35734063455da79a031a291d3b7018d145642e80c68a1b4b6c0634507a5c6031a27ecb95018d13c691580c689b34d3406344d5a37a031a269d0b5018d132e92280c6897b49dc06344b98c52031a254d22f018d129e3a480c688fb1e7c063446f897a031a232d115018d115e30180c688a7176406344058c0a031a1efc7d9018d0e7e3ef80c687371f7406343998a1a031a1c9c623018d0db631080c6865b187c06342f78c3a031a177c61b018d0ace2ed80c6850f11b47fb42439e8e11e47a4423188c20cc47aa41d38f9a074a114c60b018d085e42980c683cf2c643a78acc83c70f0417b878c82f3031c2d585b30c461de43bd87e3018e16ac2d98623082a031c0bc85b3073e16f42dc85ab0c46322c3bc876903c6038607089c083c7079c15a81e283cf031c2d585b3073e16f42dc8623108e322c3bc86d9183231246468245048633842498b4683c7031c3bc85b30b560e6c311419d9902155c64a4189a9a2455a0bcc0c70b660e7c2de85b90b56188c64587790ef603b64a589d100a6274a072ccbb0aae33b203ec6eb0d6501a606380570f862d6a02cc0c70bbe0f1c20280c700fa01a41e3825300b20fb44138f9080b301f403483c700b206dc119863b237644fa03ec0c710ee0ad41e381b707321dec1c980e480d3031c43b8217056a0164114871f06d201a4036807d078e2fc40db89cd056608c41a3407d818e0f1c2ef8405018e016443b807d001a01b4034846b107901f6063807d1f2103961b9825319d20e843f181c9125e119464c407d818e016415a8877002a532c29380e501c63e5c03e823307da0bbcb03832d0fc607240c4892e80fb031c301868f0d2215e202cc0c710ee24bc063887700b20ad41b681e300fa0f1c0db81e70f8603b40ce817881db031c0f3807d00b20ad443b8bf102de180c0768f970391079e063887700b20ad41b681e317e2079c58f8189225e05bc9d4924883cf031c43b8059056a0db438f81e300fa0f1c5f881b70fc6181467281e701db03b40b79205050e44c20cec1c907ea33949d891b883134c8c0ce81891a8d0b0e9b880c684634ec46724193832650ac6a341938326061c73041e3818e016443b83c703c60b0ca13805b00c2031c43b82b500b20da44e68bf1125e08c41ef8ddf0a3a084c4748e0f09de3b52205cead0ab23caa1efc36904260d1a118c0c7056a273443b83c7036e2e043028ce504621c7c3d783468587031c02c81e310ee177c3018217006211ac2b88be72485085e06383c726e1078e0638877078e2fc42ef8bf3284101f602c81e3018e2fc410b80c7112a21dc925807d00c2265441e4217818e225443b82b506da1c7c1e38bbb17e201f403082b283c7031c10b887700b20ad41b6871f04be0f1c5dd8bf103c60ace4e6816f0eda0d1a0f1c0c710ee177c1598655254e078c55388088567031c301877910ee177c0db87731e6a2a9caf883df002642b210bc0c710ee016415a836d042e4ad406c8d60842f031c159887700b20ad41b6892f17e2085c3198683088a05bc0bc915d1ac1085e06382b310ee016415a836d0e3e097c497877917e2177c1618603088e102c9ac82172a01102e06386030ef2177c0db86cd0a3e) (ReplayFast.packedGroup 6 0xad410a82fb05f1032e24a844500f6115c1b686f30b5a16ac04384f7044a023c065815b12fe01bc0d683ed0eca1d7c1f080f30666040443682fd05f1040615d87430cce104c2f040f387da33c437c812e8197021c26487490a36023c39c8bed095a31f2028c4d90c1d000605c8005099205ec04387490a3613dc047817701421b6c04093cf0e7251ac0198051027e03cc2568001183a4032028c54f050e1a8402887fa817305ec047805d2a2e018403c805f27fe028405c86a10ff618f47f08eeb03b6522c80140b9804e520411f8fd8804f52047fb400582f60894047854f02ee001403d802f006600c405080b90202032c01383551f0904067428e83027e520474340278a9e032c34a802724820d5411d8fc88197032c7fb813f1ff5032e35084d31e5e14cc52a8a4c8173023c0028031035600bc269807b014200cc0bd82250a9e05dc05c92410ada04fc065810103960d5418b853314990c5e0d18cfa839709142698f3d206a10dc7ee83111471040612282371d01032e26981cb019639cca408e788197040406581bf1e120d5478741cb9bba52046eb41019eea00947bd40cb819608fc7cc40cba90214cc7de8311146d02e6496808f006200bc03d803302f6153c0bb83f900a252041228f9480a3408c3e58e931bee0b5c299810122b222d418b400582f6023c2a78177010212242498005033e009c02890231e923a4c299802b063622d488291590842194405c864b1f3e3ee482282d1009204046fb405182ee153c047817b033e009c664815b08ae01441228f95047e3f640c5935718ce0a842db8633083a1fca028c1770a9e023c0bd819f004e056c028405587f6183a028c355047e39fc58a8e970df6091474a8ba11ce9009e7fb900306aa3a12002c17b0102124c2448225011e153c0bb81ab00a2452c05c80cb00aa3fdc79590031daa40242988317116a22cc88292570842009c0028deb24a6024471d40cb810212243be85b90b4e032c2ba808f035606ec3d2833901a24ab420881cb0d6102e605c90230c9a412205cc6470c8a409a02ac54f00aa3f847f18ecf1e3e3f642988315116a22cc88292570842009c0028de324a6024471a4055847e408c775904900aa0c3c298831507a222d40029105084101460408493091205ec04780510d5e02e47bb89011f3d02e60bd808100a21abc244808f0ce202e2357c489019629143be85b90f1e15d404781ab08ae1b5c24981bb044a1e949b0876504b24ab42fd86670f261b6415a87e28bf70bf46e740b98102122404784932006032c522877d0b7216dc3c78575037608dc7f087a526c20ce419982a12a6e104c05c40518f1e1f0c24480cb148a1df429285b90aea115c0bd8493037613ec112808f0bf61abc8119003046e3f843d293610d1e0ce411a876504b247d4824853114ee014458646af8912023c3578671848a19c2357c489019629143be85250b7215d40bd81bb044a023c3d29361067209648fa82451fee21ac80445fb8912032c522877d0a4a16e42ba817b092606ec112808f1f2a3e7c7c3823f1eee1e949b0833904b247d44358fa4844b115c22984cb0a3e366c7458777044a02020bdc45702f6132c6cd814482f700d40bd86650b2e1c3a0bdc37708da00d4047817b1f3e3e1c2fd808100be08fc7bb45fb88da0ddc0bd8f9f091e021c45b800082f711b420c808f0bf605ec357848f010e400438490048d5f1064236808f02f600d4040805f0ce308ec7e545fb86ee11b401a82450ce2020402f85fa8ce309141bb845708da01e4247878d0a36056c0c585fb846e3f82236c03500c2121404043d988ae16dc2d4826f0d5e15c41ec832c883719c43f140b98fe649ec15f409584fa02e405f80950e910e762fd841a83a30e7423c81d0873b0e74230846d20450e761ce902a8db7003c00980808d871b0c22d94811d251b0e74783311d191aee1988ff6819f271c06789d2873b116c81e41d18662520481041c5860a1a0c8d8845707c2251c3508305088e1a0c119845707c226c415d84430de616b435086d7073a0c142458483088e1a0c16884cb010e13dc2a7817722ee0af415f81d1214e094c1e0828b038a1b0c8f886bb0e3a1b6c6958da11ab614cc3c146db84721b6a38ecfc10cbe3c5236dcf250cbe3fc235dc6bb0c1e353c78e82391e111aee29887bf0636007c45a871711ce58622fdd0f506290c1622b851b0ade3f542fd83052952023c34fc4970e390c1622b851b0ade0aec7cd8087060a07a43508a45092d0c1626584570a3615bc22186f317d61a042fd86bb0ed61c8c34f8497011e0c1c18283c1249917ee27b84570232146c2b8819f02aa1b1424b860f0bf51b1632b870e8d77056c28d877c8d4f17fc2878277135d196e15981bd21a9138e3e989d0834b115c0d243958a3e1dda12ac4572af1069622986a6810f110c37982b30686110c26580870d8a03c415d86b709ee12740cf810b23be0e5412a8b4503490e5628d8457010e067c2b8810b0d1a110c15986f304021b6415a806f0d464c243b5425585761f0c22186f309ee183c4a586bb13a106960cf81a508ae00c495481eb09c653cc09741d1918633f43c1408783a2196c04387e7011e110c15986f3099609549f886da84ab2d143f341d1810e1f9c0478b45060d021e3f3808f0356053c985844305661bcc264834303a2))))) (q (q (q (ReplayFast.packedGroup 6 0x1c94246892d077605e415a858108de1bcc3118f05008a14542d7845725121a6c45e82750c760e74204835d19d20e3c3bb91bb25560c8449784d10af90e76237841707ca1344375880a82ff13440bf438fa5262a24a02804486ef134477e4355a96243ec16e4333857e1c1c15e431b924628844988caf12490c6615086d4862f0d7c4d640539296014c4e840df8e7e2c9a027c04f01be44cc211407380e61a8438c421f92ce25940298934812b155c4e6407380e61064350866a80e70ccc18d926706ee087c7f3804b00e60a445f48fc30cde337caff85d51d36380422693070ffa38ac9a486691de6395c04a80090632037c0458854843f0ddc18b833306aa087caed9147001a566c1e284bf09950dde19986a120610c5e19983550636087c18b851108f640b218bcdd508ae0c5c308800f001a11442628633086a14f42e4435599c214dc653431b8666367c6dc86570d060c6c408843886371a0c32b8b47043e576c8a3830b001a347421d83c5097e36cc5ee831a866711fc6cf84791b662d1c10f833300120ce6b0283370d1a4d2418b8451001a184219bc2b3097e216a199c4791b661a5410f92670666115c377829086672734983855b1a810c6e2758dc2862f11dc8ca4315889e113431983a2860f05dc2c286a1060e0c3c18b904b062a13e218bc331290240a418ac03500fe01747d7430f861e36b41988dbe861f51fc23f904a860f0c1c35081ef08ae0c3c18a8b530cea2d4418d82b3062d0c3e350817700c22ee4974830f1d3e5204748431b88ae1a845a9867516a20c6c229851f0a0217042388cf286371a8433a9195061e34b218bc4bf0b82159418f43158622416423f8db4862311e423d8dbe861f063c00f43078332007a17ec3a924c10bee1b9934b06e10be63f194bb06e50bb61768daf08c236da176c47b28fe410a147c33118210a1e46381c8846b0724112c38f0d2d08563da839280a300e402886ea810f1a8404382150a22021424e4087842a14440e880870be9085610a84150a2255cc22984f10a361f5a10ad30d17a21cb20e3cb932395035606a860f038e189a06ac60f08fe189a013c0d5004d068e3e581a309f2412a0d1c1a30229076e0ed85570ab23b920edcfcf1dc1072e313847f038f11d479e41ad88fe193a0c5cf5f08fe35620bdc45708a63c8a0aac9cd029f1614497413f855e3352080c0bb056e11040e3905081e742ccaaf40bb8dc20ada059c001087e115c15986d7072600143e1851f1d161dfc3018057019502a65bd80d70147115c36b808f00f611cc05487990d6a16a4664838707761d02046c06f00f6000421f84570a3608042b8815b08ae0db428d849509721a8c2b7406f800210fc22b84930a3608042b8856f02b64a9a002c001017600140cf80b3087e1a842a287fb0c1214d404686c2800b001405180a108ae188c1cd8001087e21443508b7b017603cc15a806e81e7058c4b886350d7e274206ac0d508b63fea06ac43f08ba1aea059c14f00ba067c27b84d301661442002c0050575028e35080bb0146000421f87fb0f5a1b6c307881327fe545c06a40bb814602ec54282b308ae110c25f83930f86015c49580351f860ddc36d80192a2e017c9ff87ad0fd9032e22b8cc90ace196a05dca850566115c01a843b0c660284000843f08e61a8c4288b1d033e463a05cc4cb096a147c28884bf0d15009e0139002812b3f9c72b828f20c901be0e780d70c79001ea6d84fd0e85001636082b30a2100060bd80b9000a0004003948100de01ec22b836d0de61324043874909ee274405d860f135a42c495489b1133e260c4e983530f9101be34a8087011e1e2c22b836d0de616ac15d82250a9e05dc03783551cd2067c0d6823f1e42271c7ac87430bf60402037c07b0992021c3a484f70a9e05dc18a88b5220a460412284ad1ba602547884007800202e4002808702f6001c0378f3b0e123cfa037c45706da1bcc26480870e9213dc03780bb0c1d01be34a8495088a01ec26480870e92023c22b8155046a4ffc048806f0196270425784b1047e3f7a065cff9047e3f6a037cde9047e3782003c609000302e400284c902f6021c3a4800100de408c815833701963e6422b836d0a361114079856d000d040604781ab0f4a0be49b040f3811e3fec22b81dd02b6062c11b8fdc8197023c7fd845706da1bcc28d82250a9e05dcaa68445000e056c0c5856d1fba40d433d8311062a22cc3b887570e2a1c5cb179032800f021c0478ffb08ae0db437984c90e9213dc2a78177062a22cc92b80bb1dc63cf422b854f0c1e29ec11a8007061e3f72037c0b9000a146c22b806f027e032c2b7406f827e115c05c80050a3605ec047856f0ae23fdc7ca8889046e3f62000c457017200141b686f302f6021c28d84f7044a023c2a78177000201bc245856f133a15c45f5819f02b6032c18392a7040203cc7a38f4b073a3d3a079c78321e214cc74c40cb8cb223aa037c45706da1bcc26480870e9213dc047806f261603cc05dc20101d901be065806f092a111422b836d0b5a0aec0cf81ad01760af4100876b0d461c8c485924c8177032c03d84c9010e1d2427b8225020204bc05d89c109fe152a080c45706da1bcc2d685ab0576446c17d82ed04b24a72079c9c109fe415432f8f5480df01ec22b836d0de616ac047815b12fe01bc0d6876507c2) (q (ReplayFast.packedGroup 6 0x67c2b885170a0e027c3de86b508be02a40598b7b0206033a051c09308be028c054c001087e115c22980870a3e15543bf819f1b09028e049811b023a11bc05182a901510476059811c82370014049408d8126000421f808d03a102660598a85091e0232049c45f01260d9c1b2809901b2105436084b50b4e1d0c87887391a1102660a881450352024c22f877306ca046c1b387dd26a2490407f8415081e1024146872501324ec41d0822704e234220a8c0930ee60d941b381450fba117c878414581261dcc08d845f034215b42e381288237024c08ac2b301971054360409381fe115c0d881af02b2024c04383b92236032c159824f0cb61b042b281150ee60e3431840cb8126148c083811c8127046c06581af02b606c422f8457028a1eac35a8507077a106414687bd02261034049414581c604bc01f87730ada04a630280ec8237032c0d8845f08a6045c23980ec8233134470e40cb835e05640d880e301fe115c8da824f0232046c0654119825e00fc01e877324ce358208ac39b035e056c0ac81b101fe2dec22b8119223606f4094824f0cb604542b282590ee6304c21d863304663582094c1070736047622f80ec822b115c127865b0dea035c26881cf0aca166c68f40ff8b5605e422140db8a46134437a83b9010e041c06d81b90dce136438f85bd0af20fa40a58c9b012e0b6c3758cb11a0e14ac32d80ec81b7273406d83e5043a0b143e183b901ae148c26886f50bee073c5d28ba30742092c4e9862b1305036e4e681cf12c6148c268899f275e274a064c2bb0b8a070c04c4091958a1d3c5814087820e0474043809105c2036c29183672166082c211813b00f203fc09487c302a205146448493071e0e5439a873d139a29140d282b501921bd4a8e84bd0d2618fc12e86b7037e04540f385d7076e134484f41bf8dea13447529069203a0d5c81d41a586ce0ee457091cf0dc60ae20a8c08701b60d9c10590b30772047417084530dd2110c0a88ae1058e473a0a8c08701b60d9c8598079023a146c3bb8f1308a6151c39e84ad08861ba407f81bb0276148c17082b501921bd4a8e84bd239e1a4c20680e90d9d036e15f8087023a114c17080db05aa05440df876d2b02041c30785690dd21f8ca5d873b23d215242168481091a1b8c37a93ab0d25054606d82d5023a0b84083815103490b8632481e9811e06aa0d2c11d034a152439e838f080a1dec06d808703d20fdc133941f093201ec17041e9823a06943bb85bb071e1dec06d953d02e90696229840506da036c16a8087023a041c247842d036206a40a881a5238e183a0a8c1510c1d06961b181750dc60af206dc11d010e024422984570d82181c221851f072a3e6c06d92e70e7a10b424080190fc6085c0de81a503d10b56180811d010e02444e0845305aa10141c987c309fa26b41ba84db90fa4274218c76f13a10c0622982d5080a0db43bd8087023a0d2c85981ab041601e40a2838f05c30af415f86e3036a473a16ac221037f021c08e84db06c61f8c09d90b2834711042fb8e1f09e9021e04381a3023a06fc0478242810f068c04394bb05c2133428d41bf823a06c41b381a9037e1f0c02b86a1010e068c2188453020e13c43f182ef01960b54af282bc8197032c3c342d5a60e183c0d6c1ad1aaa51fc7a441bf8d42047422981070d8215a44638393080a0b541b3808f0ff206fa16ac1a3023a090a0dfc1c90c1e3d941988f52834704743bb851b09ee24b408e839509ee3c343bb85af0ff6023c0d5805d139a041c8c792c90db600cc0df8523077217c4180876d075e0a8430481a2837f04741ca84f71e1a1fec083860f023a152439d84530eee16bc1c987e3010e13dc04781ab00ba146c96482d50d6e0e5478685290db61fec09987c309f6273439e87290a2e041c1fb86cb1936030c2f987c10e9611042fb8561115a22c484e880309e616743c28a57037e1b0a27bc11d072a06a435087ea810f1444229809b010e52ec08e84f10a360d9cac68777006a42ca048c3990b3d016e02d809089df15dc28e401f803e066c76e407d873e181403e4263839e098a11ec6f5039e134468f8e41047a38e2276c13f039513ae3508110898b4904033867c896313b491f862c895f139c2778e3c884323a45644313862643d421044ad88a60474abd430f8eda0b241874125824a11fc3f743f98b0e0fe2245ceeb29023b82188c47b062211e42ad8d3e848706c401a918e846308c41214477a34a0db223ac1cf0b1111c622b9192819f2704067896288c3072c7d587fa88970e543bf854d0ee511165b689ac8873119c24b803f0d8910de6f38d110482380a21ac39f0575108e27f89c0883313dc01c43f9997e359a1e8c0e3007a00621cec67f22710e0e25f821482ff1bd40bf41279a520cc469341259a72520469f4111893a0e641d18773072a04442ec851f08a6115c10a84a3094a1304261812500ce049c280844b235e141c24e83990ee6499c25a90850a1a1f8c1c183870f5e332a092c3950bb21dcc22891270d1a107c3108515246600f425a879110b104462ec87350a3e114c088811d0b2a049422b83991e461a843b9839d042a0e8e1d1847f08ea32821d1cb4129022cd21cec4a3094a18fc2258018871f114c0888c3486bb147c22984571d16366c04040f3a9ba45dc1b380f281c30ad407086a10576) (ReplayFast.packedGroup 6 0x1bc4048406f812201bc37386f080df0aec04b806f012201e40dd807b0912124c0478077001e273404980990382075a04cc9cd069e003c4e6840b01260524170828d135a207c1a98359048a10143db84fd10c60b4c75486cd021250c40688410812f01bc15d8f0d00ee025c35087fb011e50bc0d5904f0f3d025e03789cd01363c3403b809305660e4c20280968127024c7a94097801e0722049c5591d79024600782bc80fb003c3074077801e0a34307406f80021b0421f917080c70e6ca59404d9e1a08c2025c2b306d9008e0e786ec801f003c01189cd0072023c025804d133e252c2bb89d300c627441348971056a036c4c181431325018e1cf83bf0e3e105c4b183e702d24eba026c00f004600e4047847d08e6148c3cc845305660eec113404b809615740078039073611cc29180fd08a60acc113404b8aba003c01c804b057603f427d8971129615dc4e888f113a5012e2ae84d9001e008c01c808f0f8603b44b1894b0aee27444e985d7076e2ad457c890f122a1adc35f8833213a21144b88789056a1ca437a80db01ae260c0e7928f10c2184c72081f7026624b411f81a680770e6c3b6807c804700ec025841505761444159800f139a11cc760836500460c3c71586eb0c1215dc834404b8076003c01c8023036206bc071930708ce1dcc28884bf099e413c01f82b3009a012c09783b90c6257b41778d248097008c007803b035e4c1c23381790ee606c403186e707d2012a031c023001e00ec0d793070ee606c429d84670a2205e4071806305de01bc16740638076008c00781af260e1dcc2338511097e133c0d8803f009a038c037817500c603f483d8d6080df00ec011800f035e4c1c2338511056611cc4e68157061d018e3319125102e0ae2026c2b31f86021c8d1404b807e06e42bc82050bb900ee011804b0076003c01c846707320e6c1cf80ec8077008c025846707321dcc01d808706ce4f2c80d8d772b5500ee39280230096119c1cc8773001e00e402684d90e3e16f42bc83e90ad2052c4e6803b00c6406c037948f056a0c64a5986d90eda420c21b81e701221af4148406f8046012c233839902f21dcc0078039087a04bc31b81b110de4302026c6430046012c23383990ee6003c01c804d06ca03f495581b1035e02fc5c28387007e053405e914101ae0a846b0404d8046012c3b9800f009a1db465684730b4212e2026c7250046012c233839902f21dcc0078039009a06c40d4840f0812348c03b95c500de1454398886f07421ab43cb406f88ce0e64094404d8c0a008c2338399001e00e43b1804501d9012e007803900960aec2ed8481009a0d9c1b2809705c2026404991bb154218ec2c8806e81330d9c0078ec1223e10143669546812710242078725057605e41d0860501261154aa380ed0a2a1ab47f9409388120aec0bc87250c72024c2c8841f0f2e145204bc409081e0d941b382bb02f21c940078039034201ac8c284550c7621bc1d080630af205d407587770127501403bc0450251018e04b829b075d0136025800f262200e401181b1035e038c0359185009a05d41f48569279604bc01e8d60809b0f941a083852555012e00793110072008c20a81b1035e038c035918500960acc1cc86e9093a17e40ba8425169604ba025c39b073e003c01c80ec8047008c2d7800f0c461a8436b8093007204a2011c04d0126008c1b281b10d421394007803907ca21c40258399059a17e4097404b80460d9402680930aba06bc007803902ae06c4350806301e6012c04e872709ca1ee420989cd07ca21c426c8343084635b408182b519ba0a2c01b812f08a60624131404b8c0a45e494482b50cae125c1cc804a80c7024c01186a1001e00e42ae860501fa176c025c0bf0131008e026800f00721a8401186d707320b342ed86e7092e17e420a84130cae06c40d7928901c605d409781af00c610d404986051fca03cc11e82b50cfa26f2011c6a10126181400783fb02ee154c21186eb0442028c15a932f01b613447fa8dc920c6012c246903b004601dc406880f220a212c5d6820920e60764a6e839f01c1028e0c085150d65024e051800f01261a841cc80a90d021a6c2c0846f0bcd02a61b281af067a06c42ae82b509ca0d0c3dc80a88147003c9694093801e0804046c5e711d50136026800f00710136341800f011a01340d7408d8d42121c00785050d42120c243843501e6186c3418367001e0b84037d54708a9003e04686a1011a117c0078453010e132c28f8487091a062410b871b0bb1003e046824f01fe2dec0378367001e537c20a840f08121c943ef80c901c2028c90292710571003e046806f06ce003c04992eb082a028e127828d05761f7c05f848d0085024e046806f049e2dec20a80e080df0234037824f0d2a117c5bd81b10846024c243848d01e60d0c06786810d0a18142e287c3020a044c01e8d6d02060ad40514105811a033c342845f049e0d0c03781051e1602a2082c08d019e1a04302868500de2dec15a8cdd0479033e046806f035e056c5bd83cf019e0eec15a8cdd0f3208f2067c08d0d36196403781af02b60f3c22f824f068602a60818d6c8147270410f84d10d7a33f408240998a0e03b2049c08d00de06bc0ad824f0362108c28d84390d061a6c39c86591ac9023604980a308be02a404c808d09f6115c000843f0b8e))) (q (ReplayFast.packedGroup 6 0x1c4400c80cf057d032e00a80510732032c8f180b6819f358404b8509057a03440ae916106d1032e02882b302c61d5400a8051016202bc23686910092034437380b78fc61c8205ac3f106e102c63418483252612a2057c01500a211941cc84c880a302bc02882be815f003c057806111b502be0578049002a176c36b8747082a3582057c0150d061a6c24183990ca61b72054c2bd07ea0cca028c051002a0e6414286dc80a302bc05a801507320acc23684270906131c054931100a2025e058869d188a08e4632405188da012400a848305660e6405a80af084e131c054931114de109402884490c7e025c12b8c4b080a02dc15a86f4816f1b9c988806b14de02dc06882bd054e0a041d090d103f90146236804909ae005424182b3073202d40578427098e02a498882910b06273405b8019223e032c2d786e70ed216241398281019e0144071870900ed034609f8c60819f0ad40e740518dce10142d792e1223e00640249311002a0e642c18d6114de033c680956701de0c9c1b8875100a202ec3849068819f16bc0248d6106e60dac0a687ba81971b5c00a40a988ae52b422389490b45028e159863f0d925802050c00f09e101f615984768093005403e839905661a0c24186590c7e128c83c80490e9901f600a843f00fa018424280332a4e000422a86330086086203ec015073212742138429083a2e8409e404384fe09f425440158086553403e800f0142028c2378015089e1134983892f001a18cc10c82b502fd005603e8457014611bc3509267008655340508a0b001e007402082b3072610340888015015217042b284ef125d02a6aa6800f094a09bc03583d103290056237800f24ce46142b1868d1aba1dac2de8471067e50c400a800d0cfa04b42688173123e219a051c07d00860acc411800d08e6438c57986f48143010c03e80a100d6003caa680a3089a24bc3198d0b02f9028e08a807c81430acc065844e80fb0104350804300fa028422b954d05660af415f827f04fa09ec27084a503aa028c03583d10e59028e0d786f109d90286933954d003a0acc22793491c5611349838015001a18cc1a282bd1742107410c821b098a48f417f8e67035e23dc06a407d80865534350804100fa113c9a48e2b089a003431982bd04360864114827f04fa078c3f1823480fb010caa686a10082028c05087ad06d60bd4297807d0395028e021837305ce0dc4aa6801d0d4201041d182bd07da23ca021c0410d42028c22b9267087e0acc0548d61019e010a054c0010109010e02086a10146115c93382b314de358424e8469057a0344054806b0aca196c2e084c300860dc41b981670d5613b2068c49d08d20acc3468b170946130431f866701a20284194832321790346234836b29c20bac1fa88f28153115c054836b06e2041c0e586f10c1d02a605083ed05f5028e9338f0d26924c1c4e6812500ee156ca40847f1b450276042835d0009010695a80410d12027405180a901a20acc26f882300d60f6471540d188da01a48c8926714de38ac22b82b30a361702054c6651f8610746b740a390460034715845708da499c05185970dde282c8cc8cdf0ba9028e2679643104601ac715845708da499c1598a6f1ac20cdc06880cf17fa0f046bf836a808311b493380a3008202a49a49307139a01dc23f866104760b7c6b840a9a4ce11b45378d61099e133425f82b308ae034428480cf06662ff41c288d10c660e2c1e285c108760d246b0803f015254a4297836881a30afc067c415072502a636383c104a62ff4a47857908e9010605184bf003a165c332804101b20864625863f0d1a02a422b83c50a0250b2054c9cd01520326007814e81534c1c3fe84cf18ae398c2369267057a0ccc3f8822907220fcc05482ef010e24bc09f81c9063902a64e684cf18ae398c25f853f035205f409f831a814702a40518665017f107409e40a388da499c2c180a3017b0acc22140a988da499c05285030b05028e9a493070622273204ec65d0d5102661ad8820812f0acc4a484550c7e005425193ee8123124c288407b833e013203bc7ef0ab636fc7f682391f7900f600787b2802f003c3d6804d035e06a41a5807b05ea3bec16c914b01b24bdc685803d26ca0dac0e587730c660e6400b84552a8e09ec22987a10701005e00787ad0bb204bc00b8527023e01da03dc04d035e0d2c0d4800f0f5a01ec22b80ff01224d7c3be85750b76025c630832b2536551c17982e9227d025e00787ad012e1a82048c07b0122013404c917d18c1026603d804d035e0d2c00787ad2482028404bc24f00ee13f41c0409188ae01340d7800f0a36042c1f0877d0eca0dac92081c518c101ee02689cd00f631849888ea9069e091c69885591aa101ee02686a100f6121c34192b509924a4c3a4931108462a4203dc6a1001e273402681af06961eb40a488eb25aa195c32985e7092e1f3c1cc838080ef003c3d6809112c6252c11189d2809b01ec02686d7080a01dc00787ad0c1e02443f0894a8127051c5124091801e26b203dc00f0f5a023c0d580f100ee01bc3e1807b135a258c4e0894b196a2baa03dc00f00ee1eca026c04d087e0004786404d80de1f0c02b8077001e013417782f70a2202cc4e680390d42183c1a781490ff60a3c0f484bf0b821c04073404d80ee0a2400784190d42183c02640778dce) (q (ReplayFast.packedGroup 6 0x408c0158773168a00cc82282bf1ee60204325827d0c7a0174294808b091612cc027401586961dcca408331048a3e540198a3280171dcc00780848007000c00d800a80071a8400c892f003611a400a8019000600742338773099a133c15f8021097e01d406f83c503dd00863b984670b2e2ff41e0812b0bca1824093947f1d25007600d8003002a00743508773099a133c0108597057a0afc42480588043006c15e82bf181e016200ec003002a1a84233401b856600741cc86e90032008400e8003002a0e6434f842900360b344978fe5005e02d42be859909ce1632017c92f02de139490c80b502e50086127801d8d42006e00180150ee6119c2668515073201cc00c8021003a0ad400d89310d7e27b2010c003002a119c1cc801902a90076001801508ce0e6400c82b300361ccc30484730dea1f6a00dc003002a119c1cc80750c121dcc2338399097e2d0c5a083c502c1002e00c800b06e20dcc1cc82b3057a0afc00d801d0006006415981b9036e16fc010813f0d6e2c9c26f827d0ea5007615e82bf04a60fb416288f319d207942d987e30659002e0018015059a0e6400582bd057e006c00e84270086282c0174043857a0fb415f82b30d361a048b784b109e100be6b080971126036200ec003002a0e6434f401b8732000c00a82a30456312c31f84270d3d002e005801500060e647f2400b857e006424d8399000600540058d892002401c38186ff2006401413f92951f0e08e47e5400b80160064497400b8032126c1cc801b202213a400c849b191e324415f82bd00060a8415282f104f6010c203842901b2002cb0a83cb02d605f200dc2bf057a006424d80030732139c6428c83095e0a841528d6504f6010c203842901b2002cb0a83cb0da5000e159801900be006ca658003259a110c0b684d48037006400d8003002a0074a65820d010a017c24a842505660db42f58065139a24bc2bf8a77026e008c1a783cd1d61008e0f98944803b0064028805f009a005400c800300362e3c00e88eb299627341068022803b0064028805f0566194c23b401b88ae006402f804a8007006402f82b30886000c00c805f05661ba2001c01901a60064042805f00360144001801d09ba1d3415f86c90da211642d88685015202da00ec2b3262a11da001c01900a2000c042805f056a0f9c26484650e9200bca4486530c5e11648c483bd274619f42f0839f02c5006e00a80030032532c106805f010a12540629189084e273400d8b45017d000e00c805f016a0afc00c805f05661ba400c80d30006017c05e40038032532c106805f016a007400a8003054e465c03c407d827e052203cd2bb05f5000e02f80b5139a098404284ab189601e4028804306e20dcc00183ed05a20d54199882d03b501e602f80b5010a12540628427231218fc05483330d260fb43b6401d8032017c15d400b803a03648b0800a80bf0e6404240518922021200cc015003201441cc805f092a1a7c021925480bf01441cc801900be029409e405fabfe0062028c01900a203640438fc280a3005400c86a10ee600cc024c08f00f6463a00cc0490032011c02884910d41014600782bf00fa0a14026c4c90e99012602482bb002a0134166801900923f9434f865711d6003c15e82bf04521f8c2588305001e0afc15e82290fc61de40da82b30dd200f4110404d8d420062024c019008f0e643504019802a00640238467099e1dca023c019001e0054159802f0166023c03d8039009a01742a28399092a06ec36b86e9084e135c1a885b3292e000c15e82bf0502198c0748519074244fc1538cfb17da31f405d870906fe163a00dc2c100be012200cc015003202cc047807b0072006c1cc8495018a182c023805080bf091411f80dd1eed014600782bf0732109c15986e90bb633ec09e83510f860adc3c186b70da226b430c8ddb21ba45aa024c049066a08dc2ac8fe080933e7c2ac8ec6808f006c00a8399092a109c00c81bb00f2031400780b3139a023c15e82bf05320a7c15086630146000c3478049048a0d1c0ce8046809302cc4e6850b01ca011e07482830279006e00a801900f6023c059800f09561824028805f0102004400d80350a52009c36187cb05ae0af415f80491f3a0a841308c4b0c7a022c0538815103a011c427820f05ba1904771863f0456473a028c015003201ec0478243004e0144122823f1eee11747ba40518f9608dc7f0845b1fb9006600784670ee6133415f8bfd07920f041c58389070a006402884670732182400782bf0f7a0af414f82a30ee612fc15980a105de02bc3e08889035224a4380810c815f003c15f82bd04a6106a050c00f0d8207044e681c902023d92028c0190093003c18c82bc8033119c1cc8773099a003c1fc82bf17fa0f04220800f08ce0e646b087d9139900561598015073201240288019001e1ba405786890d220afc05084df0a12081c19940a1802a0e6400c800f057e1b4415980a0815f00640078015015e109c028839901460afa00cc015015e109c212846d00a20e6400c80a3057e141c36b845708aa206c4974019802a02bc2368051016201241cc86911ac2006405ac41505750066057846d002a014405880490d2235843448639084e006420280b4803300540578051016211b40248691089210a434686890196006436882be80330e6415991e32506) (ReplayFast.packedGroup 6 0x3c640178013080a1b8475b85eb21c60ad4081929f1d6900b600983e5001e115c37385b51666438416283b906c22e4c0fd8e1680271b9c202804314fe004c02883a9005a422a028c6e7008629aa009c0130dce010c22b80391449010e00986e708ae00e43078043080a014426881d7278624544228140808701443738457002600e420282b70085014620289d308ae004c01c89cd0b660f8c01689ad0f9a4f94028887b0bc601bc514893d036a2ddc49d406f935a00b43e6805110f62baa028c02d00260f8c37385ed212e077c00bc133002d00b600986e70079004e009802f004a115c4e68071005a01069f2899e802700bc0128457139a004c0388b2d122a21140208b1b125d004e012802f0026115c37384050e9601443a3834502662adc165834107da13440e781d70f0101460288133005e0094033807100824972033c4050aed014622b89cd0e96014400986e7080a019c03986f509a2073c037855f1c9901ce7d4887280df1b9c20286f509a2073c70940678e96004c22b83471399014637380d70542014400984570dce1f941a280c3005e0094033946f108a245484a8025005e0f8c22b87cd134a1b846124067805e009422b86e710ea1ffc8e285d080a3115c20280130eda1b9c3f280d700a2487c289868107da50c42f3952911b2086c6b040518dce0a8406b4043845e1bd406b8118805f10144e94013925e004c22b8042805b24bc37382ae804b1b9c4b14013805a101415d82f90b5e16942d8802d0576009427881f10846004c22b89cd0dce10142da85b325621e4c2a18737090a2e9c1818aed0eda0ca41919221027e1ea413c402d804a004c2d285af05de123c09d83b30a850096042801388ae055400982ef00e610141cc892f03ae0092009c01300de01cc22b86e708ce12743a3802d085a10ac4978649063e15040288d7f005e035c03392ff199e2d24467402f863e115c4e686e7005e073c2ad8d150332382a028c457139a1014164402f8e8e16d42d985a50b5e35fc4a08727055a1aa44678f4109e1004e037807308ae10143b68329064601d4233849d26921094233892f0b6216d42d285b3005e003400986e70846014409f8eb1030e354a028c5a509e201448764075880a115c177807302aa0e6449780250392231c1b9406f80e6115c20285a50b5e01d48be806f117a1a04556854280df115c4e686e700de01f203ac457080a02344978457139a01cc2d285af00ea1a0c95a91770a8501d6181869f084610942c2407388ae1b9c0b78327064216d42d990bc80e310140eb406f973a0dca012c025063901b622b86e71e9901462da85b3010500960c180248077173c5c4401f873e231a004c009084200aa004c00f02de00ac3b68d1300a2002415a83e72846003c1de826d007637ba004c01f000200ac0048eef07320c1a028c6f506ed002638587050e1a002477e839d1ded007e0158415003d013e4cf813512c5013618b892e808f532c106404390562732020c9ad03f224ba018c13704ed00a6014806f01360acc1c9802d88ae0552014c02905da0cec026802d20b611ec6e0402d88fe11e46db40298d4200a4016861508fe51fc826402d805a089402b8338805b2d5423f8cee805300b435082250002010c2ad89cd08ae15d42b992650a4a165c44c818d00e600a402090168053010c2ad8225006200a2021cdcd08fe41b2014c04308fe372c6b98d2f045a00a2021d06b1f7e38147508265005100c60209194805b1a841128057000205dc0c9904f007e16142c58187139a370430a8b551b96115c19c86a50c8a37342b9926500e61e7c3368717161611ac35c82d12ca100ae007892e8003000477c80431de2011c012400180863bc4012839929020cc423f8ee71dda351c37e8001177100960218ef1009e3be4028802b1a8e123c2448ee71dda191c0128ecb005a00c478085310626091411d85571dbe3b4c4168f028063010c77880510056351c2478ee7004a3b2c016804f1df2122477686470062398429983571dbe0c4c11d854f0aae3b4c98c8f0280630094765802b1a8e013c77c803100f6462411d8ed280cb15fc4e640258056351c0328f0123363b7c012806d125d0196012892f00ca39840c78ebc80db066c75e4065809e3be401280431de201440158d4700661224a6591891da6019412682f5047e3b7a032c0431de200ac6a38051091e1ca42c8402580863bc4028802b1a8e123c773804f1df205dc03d8024805701c4324804f1df200ac1238eca8057013c77c80431de201c401587730cca09246858ede80a3010c2888ef0809f010c77880911a8e010c778851100a2010c778848d1dce121c02792d506123c02027ceed1e0615d404a404da28e576c006861d2b35010e27d82ba8057351c23f8d470d2a010c781868d1d7a00ac0d7804f0a9e013422a404f939a111c120929b1da5010e2438ef90912351c3a5804f008501460cc8ebc809f4c443a381dd0725013677c806d008709047694025804a3982017cb17223d00ae244892f0332351a010c03518d5007622b8720803706dc267850d09a60f0c380825a8033006c198801880372d04a3f8cb8803311fc59c400b8ee6273400a8027001601ec0a74015811e0212005c1d10016005436189cd02a6110481180190f96194400d884f22a63dfc432401b85ae0b7413082be8033)))) (q (q (ReplayFast.packedGroup 6 0x5114307805d0291008600082b306da1dec0108087083e1134005801905c9008600082b306da00b40058019004100b600082b306da099c3f484ed0722008629c8382803b00043bd86030f0e14040bd882309d61f041c880b880370004009801b0ec2007c35082b3072603ec217844b08c24c74686803d09d5006e00080130422007c00d86a10ef60acc9a4800b2446303c1c9836d010e1ebc25f8c4b0a7a008400c401b803e0074350801a803b007c009821100124d248c284e30bb2007421780fa80370004025801f00261dec00483fb05660e4c3d887af1896006c8428021035a1dcc00c813f085e02e425f83f11af10086000801300120fec0bd89cd001610bc01083f10c1e071c24d80150815006e00080130566012c1c987b10e96007c6068049003500ae37289828037000401682b3002613ec3bd800907f606b43b98019017212fc3808215139a0b8428b860f02661b2c37180c313061b940d1401781f64eca009c9d3000200241fd82b3003600043708779002606e400b800907f61b5c018892f0056030c36a90a30dea0fbc10981d312e207ac0b88e6300cd00ae28183d70f9a00ac03489cd093e0f12018c0010dae140c00b80091bb6244c4018911100217f437084d906f21bac4e6806f005604cc06184d48027274c018803900120fec0098017009e00241fd805100b204fc02b4059801200f402bc99322ce398c4b840518012376c48b880716ed00e60e68008805300043908028806300241fd8013002e00e44b385ff00a200c43e182868063002400b8c0f12ea048c2ff802d144207e41fd83250d4e00c44d18133139a272c149801c80a3005c0168a21036e265c000800903f2005c1fd83fd013221ec4e690970a3e46cc0ef89a3026649943b3875f03ae00743f187790eba3abc1e24039802e002401c8b9d00ae459c0284057801201c403a40518f9a014402c84d100e60d6c3cd895480a31f3415589510cf225a201cc92f005b00e408b8050802f015c016800913a61f3403b806d002e1ef448d8ddb212a245c48f880704be26ec498401793a600b402b8016808b245c4038046802f01b400487cd00f2011448c80170a1d011603680090752011203cc093001101b603b806d125d01de004807700aa1e9c4974077a2ce25c203ac1f9056225441ad81d280af015c016800913a625c41d382972115012e000804a80af015c004802d00e2274c3e690850dc217f417e894a80e71f3403986010dee49841d2897680e71f344aa83a522d101c6842861680af0d7c004404f800200241fd82b3003500b600086d702c200b400483fb125e204c15e4045a116002201dc401134500b600f815f139900ae2208ddb0dc2244c40184f4803f000436b401b8fc60e4a004c009135a006c159847280370004007892f13a60acc1b686d70726188c0bc87c313a2007c4e6940712c6162c4e3817b09d6006c4a5803b05c5007e00086d70191002600489ad13a60e6c39580010736267c007892f009e1c84000839b0d6a18143a5896307b6003c01d8c3b0dbe17fc1be88431082200c400806f139a1d6c0014009801226b4000800f005624bc4b1899f009e52f441f883310d2143c3e1802d15961894022897112961ca407a8b371326007c4e3401d803a00a2015c3ad12961c7c4e883b7133e003c497802d0f46088412785bd0372015c3ce89c6801300244d6871f005600b63e289d08057267c00082b3005a0e6422184a7139a20ac01540698a06491a02bc00102e202e4275402d800200b41ee857901860fa400781b90566140c923849f1af2170429280028013015c004806d00d101be28184410ad61582036c00f210a183a034d0850075015e00082b30f860e4a004c03d001200eea11892e8013258c00080090c4a26b2004c0010f460acc01d839908860cb400487e2807725c40db87a300ae26b4283800900d227442bb89c7076a00ea034c0010ce6132a004c6eb0011019e0bb857a806307e40184051816602b2023c1f515d5010e0dc860c805f1eac2c9402d82f201a2012c7c70519004e00983e307aa26ba009c83712b100060218025002600ac37384052846274c4b185770b8e141c09b809f00021f0c1cf8781278627442bf81cf121e1d6415a8857026225c2000c40513a61b9c4b183e30086004c0158137004a508c2838577001e17b42d882bb09f600b44e887c50afe1c4c3c0800121d2271c30481cf056a01b435b861e805b009415d80130dce00aca118043005e2f3415c8013056a0f949d183bd005a16d42d985a527ae20a43d4928a805b0094009802b0dce508c00985c70a0e00dc1de85eb07ce10148718043001e115c2da85b3103e00bc01691d50436016414e82a30742011c15d93a30642014402f923a80a3101487191d508ae207c8728043004a004c015831f000601dc16f8103253e091c0c18d40808f004c00784570dce0bbc20a83451752011c233404388ae2732012c457004a2732017c01308ae1b9c20282c90011009601780510f8a004c373800f08ae010c0b7802505de08741f2802b0b6a16cc4e889631326145402283bf16361adc3948417107e0d2c190885710d20e849d3827512e101463738043026600bc2878962804b010c099802f00ce0aec3e1925d0049010e01780130056010c15d87c3004a04dc2874043802600ac37385850732) (q (ReplayFast.packedGroup 5 0x241fd8025030a13644a5899f13a615dc0eb81b30e5e1284061825127fe2732004c9d1001224bc005801308a6004400a89c68023000c00889b101d900564e6800313821dbc47e85d30eea0024497800b0022000c4e082950366252a009c001000627043b788fd0ba61dd4004892f00160fec1c980130fc6021c0018011138226c44e6894b138e06cc14a401380060024497800b13821dbc48488070fa613644cf810f132500463d587bd0321002e004892f07f61eb44a5896309c6000c4e084db008d00264e887d3000627043b78909100e002414b8c048013002c4e38003138227443b78909100e1f4c00481ff180900260048b9d129500264c98003138227443b78907100a1f4c35e835b0022004c4e980091295004e0ff91228013242440380c700124b3c2f7897107a62dcc4c1809f019900461ad800313821dbc48488070fa60eac1eb83fe801b0e940fc86788017000c4e0800b1c3220ec48484308017252c00589d3000627044e881e10edd002e4e887d300160dec1ea89630406264c3a280f88017000c4e083ab0fa61dbc484880700120a5c2014009818e080c4b88745112d00161e3850d01560b0c01b8699018e4c4c0cb84d10dea016c2be4003800600241fd82be80070004009800907f6002c0018005230a460c15e40058002000c00f80130016006c108800907f60044862800d1f56018498e80052abe1f0403f92e9093600cc01795710b9500360068013003e002c00483fb0d42421468680d48023002c00f86a1210a00b2006c00b0036007c18a801b003e000c009800b0012084427180150d420064008800d007e10cc01a802f08a211c400b826b18b601540154019803e004c005801b00120fec9338003087618cc18580a88007004c00f800b1c56208c035825500050056014918500d6208c314400b803e1a8400080090026006c00f877b0566002c7e18015035a00642339085099a12fc26785c10a12007200ac00105660db402f801f001600d4024400b802a00241fd801b003e002c3b98027000a42143fd849b280e04fa00ac01f0d420054005809d0ee5005600080090026007c00d86a1009642143bd82b30b2e133425f84cf0a1200540d680190b82007602a92cf24fa1e543e082a92136523c21d401b803e1a84000801b003e004c159801d00420e4c1b69085005a002c21784bf00621f0401c8c530a4235a41cb868a80730004009801b00621f0483380028063004c00483fb2a7500b6000801300120fec1338f0d0fd238ac1fa860f005700ac0c5402180120fec009801f003600744e68001003a08443bd82b306da42140108f0d001614e425f853d0086) (ReplayFast.packedGroup 4 0xb9c9064007800200141cd8c3b000615e406186df0d6a181423e800f125e270461085f7139a118c25a8009000e17a42f290f11cde066c1b785c2801300042f785bd0af206e41cd8c3b0ef6003c1dc80630f32022415c92170cee313a002c9ad000a271c0068993001252ec35b800b13a60f5c1fd81d7000615444e0400d801a002c4e983d707f6075c00289c70012000c4e08011133e004c49788df0272252c4e681210a22132a009c011133e0d341d2800d07f6002c0eb89d300260fcc6368982802700040068011133e0fec00581d713a64fec18681ec8023003400589d307ae0fec0eb80090006270426c83ef125e177c46f894a801b002c4e98963001a252c11189b50016274c1fd8963001a183c300894b07521f444c180031382075c0b28971044600243bc8011036a0132008c3fb12c60034005894b13a61114111400d87f6002c0eb89d3000a271c0048025125e00340fc89931eb6272c02089cc800b002c00280110012009449782970012009449789d30f9a376c42f891680230fec002800b12c6252c4e981d7008a376a005c4fd00110016000852d00121de43798003037200141ef80c0800b002c4978065280e002c49783fb000a075c4a58e19106220cc848887d1bb600ea002c003138200144e9939312e1002e00189c10b9a))) (q (ReplayFast.packedGroup 2 0x252c4b189c701ee267a005c00508fa002400386b50c0a0e6c007892f0eca08744e690f10bca1d0c0958e6f0afe008c53b400980020e6c36640078002001c453889f000a17bc2de857903720e6c61d86050d0e1ad423e83eb0ef6000c4e089d10976027c84183bb056a12dc3cc9299291e53cc1d0832f0516) (q (ReplayFast.packedGroup 1 0x1f0c1cf80ed13a20eb413686bd0ba6258c4c983b10aee2be2000c0010006001400386230caa014a003c9d30016001400480070d6a11f4007892f13a2) (ReplayFast.packedGroup 0 0x31382001c3d180050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37786 : (runProg 6 (evenMask 217) (s37786,get4 s37786 0) p37786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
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
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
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
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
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
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h44 h60 h72 h80 h84 h88 h103 h108 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4037 u8 8) u60 60) u72 72) u124 124)
  have u81 := (R (R (R (R Z4038 u8 8) u60 60) u72 72) u124 124)
  have u33 := (R (R (R (R Z4039 u8 8) u60 60) u72 72) u124 124)
  have u97 := (R (R (R (R Z4040 u8 8) u60 60) u72 72) u124 124)
  have u20 := (R (R (R (R (R Z4796 u8 8) u60 60) u72 72) u84 84) u124 124)
  have u39 := (R (R (R (R (R Z4880 u8 8) u60 60) u72 72) u103 103) u124 124)
  have u56 := (R (R (R (R (R Z4898 u8 8) u60 60) u72 72) u120 120) u124 124)
  have good : Claims4 f s37786 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3333,Z7697,(R u1 Z3 1)⟩,⟨Z790,Z5006,Z790,Z790⟩,⟨Z1629,Z6290,Z1629,Z1629⟩,⟨(R u45 Z2398 45),Z7022,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3618,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u88 Z1135 88),Z5430,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1845,Z6500,Z1845,Z1845⟩,⟨(R u113 Z2603 113),Z7221,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z482,Z3875,Z482,Z482⟩,⟨Z1354,(R (R Z5814 u60 60) u124 124),Z1354,Z1354⟩,⟨(R u39 Z2035 39),Z6690,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u56 Z2845 56),Z7396,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z571,(R (R Z4820 u8 8) u72 72),Z571,Z571⟩,⟨(R u29 Z1483 29),Z6100,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u44 Z2247 44),Z6815,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3158,Z7498,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3385,Z7733,(R u1 Z38 1)⟩,⟨(R u20 Z941 20),(R (R Z5055 u60 60) u124 124),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1736 u33 33),(R Z6336 u80 80),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z7081 u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z256,Z3675,Z256,Z256⟩,⟨(R u88 Z1180 88),Z5526,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6546,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z7282,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z503,(R (R Z4738 u8 8) u72 72),Z503,Z503⟩,⟨Z1389,Z5962,Z1389,Z1389⟩,⟨(R u109 Z2115 109),Z6748,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2933 113),(R Z7415 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z594,(R (R Z4847 u8 8) u72 72),Z594,Z594⟩,⟨(R u93 Z1499 93),Z6150,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2306 45),Z6845,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3209,Z7534,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3463,Z7774,(R u65 Z71 65)⟩,⟨(R u20 Z999 20),(R (R Z5154 u60 60) u124 124),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u39 Z1770 39),Z6372,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2522,Z7124,Z2522,Z2522⟩⟩,⟨⟨(R Z299 u72 72),Z3735,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1254,Z5666,Z1254,Z1254⟩,⟨Z1953,Z6586,Z1953,Z1953⟩,⟨(R u56 Z2750 56),Z7309,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z534,(R (R Z4758 u8 8) u72 72),Z534,Z534⟩,⟨Z1408,Z6006,Z1408,Z1408⟩,⟨Z2182,Z6774,Z2182,Z2182⟩,⟨(R Z2994 u124 124),(R Z7450 u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z683,(R (R (R (R Z4873 u8 8) u60 60) u72 72) u124 124),Z683,Z683⟩,⟨(R u93 Z1531 93),Z6210,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2328 109),Z6873,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3263,Z7558,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3540,Z7811,(R u65 Z118 65)⟩,⟨Z1095,(R (R Z5232 u60 60) u124 124),Z1095,Z1095⟩,⟨(R u44 Z1823 44),Z6420,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2556 113),Z7187,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3829,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1329,Z5754,Z1329,Z1329⟩,⟨Z1975,Z6656,Z1975,Z1975⟩,⟨(R u56 (R u39 Z2795 39) 56),Z7353,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z554,(R (R Z4779 u8 8) u72 72),Z554,Z554⟩,⟨Z1440,Z6046,Z1440,Z1440⟩,⟨Z2215,Z6793,Z2215,Z2215⟩,⟨Z3042,(R Z7476 u80 80),Z3042,Z3042⟩⟩,⟨⟨Z748,Z4931,Z748,Z748⟩,⟨(R u29 Z1568 29),Z6254,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2360 109),Z6961,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R Z3311 u120 120) u124 124),Z7599,(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3341,Z7702,(R u1 Z12 1)⟩,⟨(R Z802 u8 8),Z5023,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u88 Z1637 88),(R Z6300 u80 80),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u109 Z2420 109),Z7039,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z194,Z3633,Z194,Z194⟩,⟨Z1140,Z5441,Z1140,Z1140⟩,⟨Z1851,Z6512,Z1851,Z1851⟩,⟨(R u113 Z2613 113),Z7245,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z488,Z3879,Z488,Z488⟩,⟨Z1358,Z5842,Z1358,Z1358⟩,⟨(R u56 Z2044 56),Z6700,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 Z2852 56),(R Z7401 u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u44 Z575 44),(R (R Z4826 u8 8) u72 72),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u93 Z1487 93),(R Z6110 u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u44 Z2255 44),Z6830,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3181,Z7514,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3422,Z7739,(R u1 Z43 1)⟩,⟨Z979,(R (R Z5099 u60 60) u124 124),Z979,Z979⟩,⟨Z1751,(R Z6346 u80 80),Z1751,Z1751⟩,⟨(R (R Z2487 u80 80) u108 108),Z7086,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R Z273 u8 8),Z3684,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u88 Z1184 88),(R (R Z5595 u60 60) u124 124),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R (R Z1920 u97 97) u103 103),Z6554,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u113 Z2708 113),(R Z7293 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z507,(R (R Z4744 u8 8) u72 72),Z507,Z507⟩,⟨Z1393,Z5974,Z1393,Z1393⟩,⟨(R u109 Z2128 109),Z6758,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2946,(R Z7422 u80 80),Z2946,Z2946⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4852 u8 8) u72 72),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1503 29),Z6162,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2315 109),Z6850,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3234,Z7538,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3470,Z7784,(R u1 Z90 1)⟩,⟨(R u20 Z1009 20),Z5163,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1801,Z6384,Z1801,Z1801⟩,⟨(R u49 Z2527 49),Z7137,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u39 Z320 39),Z3756,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u93 Z1287 93),(R (R Z5695 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1960,Z6596,Z1960,Z1960⟩,⟨Z2770,Z7316,Z2770,Z2770⟩⟩,⟨⟨Z538,(R (R Z4763 u8 8) u72 72),Z538,Z538⟩,⟨Z1412,Z6014,Z1412,Z1412⟩,⟨(R Z2186 u108 108),(R Z6779 u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z2998 u124 124),(R Z7455 u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z696,(R (R Z4887 u8 8) u72 72),Z696,Z696⟩,⟨(R u93 Z1535 93),Z6218,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2332 45),Z6879,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3268,Z7578,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3564,Z7838,(R u65 Z128 65)⟩,⟨(R Z1117 u24 24),(R (R Z5255 u60 60) u124 124),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u44 Z1827 44),Z6432,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2575,(R Z7194 u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z446 65),Z3847,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1336,Z5773,Z1336,Z1336⟩,⟨(R u39 Z1984 39),Z6664,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u39 Z2807 39),Z7362,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z558,(R (R Z4800 u8 8) u72 72),Z558,Z558⟩,⟨(R Z1460 u84 84),Z6060,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2232,Z6798,Z2232,Z2232⟩,⟨(R Z3046 u124 124),(R Z7484 u80 80),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z771 u80 80),Z4957,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1582 93),Z6262,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2364 109),Z6982,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R (R Z3315 u120 120) u124 124),Z7619,(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3355,Z7708,(R u65 Z21 65)⟩,⟨Z926,Z5028,Z926,Z926⟩,⟨Z1645,(R Z6314 u80 80),Z1645,Z1645⟩,⟨(R u44 Z2448 44),Z7059,(R u44 Z2448 44),(R u44 Z2448 44)⟩⟩,⟨⟨(R u65 Z221 65),Z3641,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1169 u24 24),Z5466,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1860,Z6520,Z1860,Z1860⟩,⟨(R u113 Z2617 113),Z7255,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z495,Z3883,Z495,Z495⟩,⟨Z1369,(R (R Z5860 u60 60) u124 124),Z1369,Z1369⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6729,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u56 (R Z2864 u24 24) 56),(R Z7406 u80 80),(R u56 (R Z2864 u24 24) 56),(R u56 (R Z2864 u24 24) 56)⟩⟩,⟨⟨Z579,(R (R Z4833 u8 8) u72 72),Z579,Z579⟩,⟨(R u93 Z1491 93),Z6130,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u44 Z2264 44),Z6835,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3197,Z7519,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3451,Z7754,(R u65 Z63 65)⟩,⟨(R (R Z985 u81 81) u84 84),Z5120,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1756,Z6358,Z1756,Z1756⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7092,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z290,Z3721,Z290,Z290⟩,⟨Z1193,Z5612,Z1193,Z1193⟩,⟨Z1940,Z6562,Z1940,Z1940⟩,⟨(R u113 Z2720 113),(R Z7299 u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z511,(R (R Z4749 u8 8) u72 72),Z511,Z511⟩,⟨Z1400,Z5986,Z1400,Z1400⟩,⟨(R u44 Z2150 44),(R Z6764 u80 80),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2978,(R Z7439 u80 80),Z2978,Z2978⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4861 u8 8) u72 72),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1507 29),Z6182,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2319 109),Z6857,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3244,Z7543,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3498,Z7793,(R u1 Z100 1)⟩,⟨(R u29 Z1057 29),Z5177,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6400,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u49 Z2532 49),Z7148,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3763,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1307,(R (R Z5714 u60 60) u124 124),Z1307,Z1307⟩,⟨Z1966,Z6610,Z1966,Z1966⟩,⟨Z2780,Z7326,Z2780,Z2780⟩⟩,⟨⟨Z543,(R (R Z4769 u8 8) u72 72),Z543,Z543⟩,⟨Z1416,Z6022,Z1416,Z1416⟩,⟨(R u44 Z2191 44),(R Z6784 u80 80),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R Z3020 u60 60),(R Z7459 u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z719 u80 80),(R (R (R (R Z4901 u8 8) u60 60) u72 72) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1554 29),Z6226,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2336 45),(R Z6938 u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u56 Z3278 56),Z7583,(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩,⟨⟨⟨Z141,Z3589,Z7846,Z141⟩,⟨(R u88 Z1122 88),(R (R Z5282 u60 60) u124 124),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1831,Z6440,Z1831,Z1831⟩,⟨(R u49 Z2579 49),(R Z7200 u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z459,Z3855,Z459,Z459⟩,⟨Z1344,(R (R Z5787 u60 60) u124 124),Z1344,Z1344⟩,⟨(R u39 Z1998 39),Z6672,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R Z2835 u120 120),Z7376,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z562,(R (R (R (R Z4810 u8 8) u60 60) u72 72) u124 124),Z562,Z562⟩,⟨(R (R Z1464 u84 84) u124 124),Z6078,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R Z2237 u108 108),Z6804,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3050 u124 124),(R Z7488 u80 80),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z776,Z4965,Z776,Z776⟩,⟨(R u93 Z1592 93),Z6274,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6987,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3319,Z7624,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3375,Z7723,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z932 u81 81) u84 84),(R (R Z5044 u60 60) u124 124),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1712,(R Z6328 u80 80),Z1712,Z1712⟩,⟨Z2459,(R Z7073 u80 80),Z2459,Z2459⟩⟩,⟨⟨(R u65 Z233 65),Z3647,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1175 88),(R (R Z5496 u60 60) u124 124),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R Z1868 u108 108),Z6532,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2675 u120 120) u124 124),Z7262,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z499,(R (R Z4733 u8 8) u72 72),Z499,Z499⟩,⟨Z1380,(R (R Z5872 u60 60) u124 124),Z1380,Z1380⟩,⟨(R u45 Z2084 45),Z6735,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u49 Z2901 49),(R Z7410 u80 80),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4838 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u93 Z1495 93),Z6138,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R u44 Z2268 44) u60 60),Z6839,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3205,Z7525,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3456,Z7761,(R u65 Z67 65)⟩,⟨(R u20 Z992 20),(R (R Z5135 u60 60) u124 124),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1761 u97 97),Z6368,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2511 113),Z7103,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3729,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120),(R (R Z5640 u60 60) u124 124),(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120)⟩,⟨Z1947,Z6578,Z1947,Z1947⟩,⟨(R u56 Z2736 56),(R Z7304 u80 80),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z522,(R (R Z4754 u8 8) u72 72),Z522,Z522⟩,⟨Z1404,Z5994,Z1404,Z1404⟩,⟨Z2170,Z6769,Z2170,Z2170⟩,⟨Z2990,(R Z7444 u80 80),Z2990,Z2990⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4866 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1527 93),Z6194,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2323 109),Z6869,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3258,Z7553,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3530,Z7806,(R u1 Z104 1)⟩,⟨(R u93 Z1082 93),(R (R Z5191 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1819,Z6412,Z1819,Z1819⟩,⟨(R u113 Z2552 113),Z7159,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3773,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1322,Z5742,Z1322,Z1322⟩,⟨Z1971,Z6620,Z1971,Z1971⟩,⟨(R Z2784 u120 120),Z7347,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z547,(R (R Z4773 u8 8) u72 72),Z547,Z547⟩,⟨(R u20 Z1424 20),Z6034,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u44 Z2198 44),(R Z6789 u80 80),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R Z3024 u60 60),(R Z7465 u80 80),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z724,Z4915,Z724,Z724⟩,⟨(R u29 Z1564 29),Z6242,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2356 109),Z6950,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3293,Z7588,Z3293,Z3293⟩⟩⟩,⟨⟨⟨Z176,Z3613,Z176,Z176⟩,⟨Z1131,(R (R Z5300 u60 60) u124 124),Z1131,Z1131⟩,⟨(R u44 Z1835 44),Z6448,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u49 Z2589 49),Z7209,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z475,Z3866,Z475,Z475⟩,⟨Z1349,Z5801,Z1349,Z1349⟩,⟨(R u39 Z2002 39),Z6680,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R Z2839 u103 103),Z7387,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z566,(R (R Z4815 u8 8) u72 72),Z566,Z566⟩,⟨(R u29 Z1470 29),Z6088,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2241,Z6809,Z2241,Z2241⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7493,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z783,(R (R Z4988 u60 60) u124 124),Z783,Z783⟩,⟨Z1604,Z6282,Z1604,Z1604⟩,⟨(R u45 Z2394 45),Z7010,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3326,Z7689,Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3335,Z7699,(R u1 Z4 1)⟩,⟨Z793,(R (R Z5009 u60 60) u124 124),Z793,Z793⟩,⟨(R Z1630 u24 24),Z6292,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u109 Z2409 109),Z7025,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3619,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u88 Z1136 88),Z5432,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1847,Z6502,Z1847,Z1847⟩,⟨(R u113 Z2604 113),Z7238,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z483,Z3876,Z483,Z483⟩,⟨Z1355,(R (R Z5815 u60 60) u124 124),Z1355,Z1355⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6692,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u56 Z2846 56),Z7397,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u44 Z572 44),(R (R (R (R Z4823 u8 8) u60 60) u72 72) u124 124),(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u93 Z1484 93),Z6102,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u44 Z2249 44),Z6816,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3169,Z7500,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3413,Z7735,(R u1 Z39 1)⟩,⟨(R u20 Z942 20),Z5056,(R u20 Z942 20),(R u20 Z942 20)⟩,⟨(R Z1737 u33 33),(R Z6338 u80 80),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R (R Z2484 u80 80) u108 108),Z7082,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z267,Z3677,Z267,Z267⟩,⟨(R u88 Z1181 88),(R (R Z5585 u60 60) u124 124),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u109 Z1905 109),Z6548,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z7285,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z504,(R (R Z4739 u8 8) u72 72),Z504,Z504⟩,⟨Z1390,Z5964,Z1390,Z1390⟩,⟨(R u109 Z2116 109),(R Z6749 u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2934 113),(R Z7417 u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z599,(R (R Z4848 u8 8) u72 72),Z599,Z599⟩,⟨Z1500,Z6154,Z1500,Z1500⟩,⟨(R u45 Z2312 45),Z6846,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3211,Z7535,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z87,Z3464,Z7775,Z87⟩,⟨(R u20 Z1003 20),Z5158,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1789 u33 33),Z6378,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2523 49),Z7128,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z300,Z3738,Z300,Z300⟩,⟨(R u29 Z1255 29),(R (R Z5669 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1954,Z6588,Z1954,Z1954⟩,⟨Z2754,Z7311,Z2754,Z2754⟩⟩,⟨⟨Z535,(R (R Z4759 u8 8) u72 72),Z535,Z535⟩,⟨Z1409,Z6008,Z1409,Z1409⟩,⟨(R Z2183 u108 108),Z6775,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z2995 u124 124),(R Z7451 u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z684,(R (R Z4874 u8 8) u72 72),Z684,Z684⟩,⟨(R u93 Z1532 93),Z6212,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2329,Z6874,Z2329,Z2329⟩,⟨Z3264,Z7559,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3542,Z7813,(R u65 Z125 65)⟩,⟨Z1105,Z5234,Z1105,Z1105⟩,⟨Z1824,Z6426,Z1824,Z1824⟩,⟨(R u113 Z2557 113),(R Z7191 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3830,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1330,Z5768,Z1330,Z1330⟩,⟨Z1976,Z6658,Z1976,Z1976⟩,⟨(R u56 Z2796 56),Z7356,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z555,(R (R (R (R Z4781 u8 8) u60 60) u72 72) u124 124),Z555,Z555⟩,⟨Z1442,Z6050,Z1442,Z1442⟩,⟨Z2229,Z6795,Z2229,Z2229⟩,⟨Z3043,(R Z7477 u80 80),Z3043,Z3043⟩⟩,⟨⟨Z750,(R (R Z4934 u60 60) u124 124),Z750,Z750⟩,⟨(R u29 Z1569 29),Z6256,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2361 109),Z6962,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R Z3312 u120 120) u124 124),Z7602,(R (R Z3312 u120 120) u124 124),(R (R Z3312 u120 120) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3351,Z7703,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z883,Z5024,Z883,Z883⟩,⟨Z1639,(R Z6306 u80 80),Z1639,Z1639⟩,⟨(R u109 Z2421 109),(R Z7053 u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3635,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1146,(R (R Z5451 u60 60) u124 124),Z1146,Z1146⟩,⟨Z1854,Z6514,Z1854,Z1854⟩,⟨(R u113 Z2614 113),Z7247,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z489,Z3880,Z489,Z489⟩,⟨Z1359,(R (R Z5850 u60 60) u124 124),Z1359,Z1359⟩,⟨(R u56 Z2047 56),Z6704,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u56 Z2854 56),(R Z7402 u80 80),(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨Z576,(R (R Z4827 u8 8) u72 72),Z576,Z576⟩,⟨(R u93 Z1488 93),Z6114,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u44 Z2257 44),Z6831,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3182,Z7516,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3425,Z7742,(R u1 Z44 1)⟩,⟨Z980,Z5100,Z980,Z980⟩,⟨Z1752,(R Z6348 u80 80),Z1752,Z1752⟩,⟨(R u49 Z2490 49),Z7087,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z281,Z3688,Z281,Z281⟩,⟨Z1186,(R (R Z5605 u60 60) u124 124),Z1186,Z1186⟩,⟨Z1924,Z6556,Z1924,Z1924⟩,⟨(R u113 Z2713 113),(R Z7294 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z508,(R (R Z4745 u8 8) u72 72),Z508,Z508⟩,⟨Z1394,Z5976,Z1394,Z1394⟩,⟨(R Z2133 u97 97),Z6761,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2965,(R Z7435 u80 80),Z2965,Z2965⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4854 u8 8) u72 72),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1504 29),Z6170,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2316 109),Z6851,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3235,Z7540,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3471,Z7785,(R u1 Z91 1)⟩,⟨Z1042,Z5164,Z1042,Z1042⟩,⟨Z1811,Z6386,Z1811,Z1811⟩,⟨(R u49 Z2528 49),Z7139,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3758,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1292 93),Z5697,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1961,Z6600,Z1961,Z1961⟩,⟨Z2777,Z7319,Z2777,Z2777⟩⟩,⟨⟨Z539,(R (R (R (R Z4765 u8 8) u60 60) u72 72) u124 124),Z539,Z539⟩,⟨Z1413,Z6016,Z1413,Z1413⟩,⟨Z2187,(R Z6780 u80 80),Z2187,Z2187⟩,⟨Z2999,(R Z7456 u80 80),Z2999,Z2999⟩⟩,⟨⟨Z714,(R (R Z4889 u8 8) u72 72),Z714,Z714⟩,⟨(R u93 Z1536 93),Z6220,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2333 45),Z6882,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u56 Z3272 56),Z7579,(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3566,Z7841,(R u65 Z129 65)⟩,⟨(R Z1118 u24 24),(R (R Z5265 u60 60) u124 124),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1828,Z6434,Z1828,Z1828⟩,⟨(R u49 Z2576 49),(R Z7196 u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3848,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1337,(R (R Z5776 u60 60) u124 124),Z1337,Z1337⟩,⟨(R u39 Z1987 39),Z6666,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2828,Z7364,Z2828,Z2828⟩⟩,⟨⟨Z559,(R (R Z4801 u8 8) u72 72),Z559,Z559⟩,⟨(R (R Z1461 u84 84) u124 124),Z6062,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2233,Z6800,Z2233,Z2233⟩,⟨(R Z3047 u124 124),(R Z7485 u80 80),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z772 u80 80),Z4960,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1583 93),Z6264,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2365 109),Z6983,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R (R Z3316 u120 120) u124 124),Z7620,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3359,Z7718,(R u65 Z24 65)⟩,⟨Z927,Z5036,Z927,Z927⟩,⟨(R u88 Z1647 88),(R Z6316 u80 80),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2449,Z7064,Z2449,Z2449⟩⟩,⟨⟨(R u65 Z226 65),Z3642,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1171 u24 24),(R (R Z5470 u60 60) u124 124),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1863,Z6524,Z1863,Z1863⟩,⟨Z2626,Z7259,Z2626,Z2626⟩⟩,⟨⟨Z496,Z3884,Z496,Z496⟩,⟨Z1370,(R (R Z5861 u60 60) u124 124),Z1370,Z1370⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6730,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u56 (R Z2865 u24 24) 56),(R Z7407 u80 80),(R u56 (R Z2865 u24 24) 56),(R u56 (R Z2865 u24 24) 56)⟩⟩,⟨⟨(R u44 Z580 44),(R (R (R (R Z4835 u8 8) u60 60) u72 72) u124 124),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u93 Z1492 93),Z6132,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R u44 Z2265 44) u60 60),Z6836,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨Z3199,Z7521,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3452,Z7756,(R u65 Z64 65)⟩,⟨(R (R Z986 u81 81) u84 84),Z5122,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1757,Z6360,Z1757,Z1757⟩,⟨(R u113 Z2506 113),Z7093,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z291,Z3725,Z291,Z291⟩,⟨Z1200,Z5618,Z1200,Z1200⟩,⟨Z1943,Z6564,Z1943,Z1943⟩,⟨(R u113 Z2726 113),(R Z7301 u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z512,(R (R Z4750 u8 8) u72 72),Z512,Z512⟩,⟨Z1401,Z5988,Z1401,Z1401⟩,⟨(R u44 Z2151 44),Z6765,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2979,(R Z7440 u80 80),Z2979,Z2979⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4862 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1508 29),Z6184,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2320 109),Z6858,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3245,Z7544,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3503,Z7794,(R u1 Z101 1)⟩,⟨(R u93 Z1070 93),(R (R Z5180 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1815 u97 97),Z6406,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2549 113),Z7150,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3764,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1309,(R (R Z5722 u60 60) u124 124),Z1309,Z1309⟩,⟨Z1967,Z6612,Z1967,Z1967⟩,⟨(R Z2781 u120 120),Z7331,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z544,(R (R Z4770 u8 8) u72 72),Z544,Z544⟩,⟨(R u20 Z1418 20),Z6024,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u44 Z2193 44),(R Z6785 u80 80),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R Z3021 u60 60),(R Z7460 u80 80),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R Z720 u80 80),(R (R (R (R Z4902 u8 8) u60 60) u72 72) u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1555 29),Z6232,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2337 45),(R Z6941 u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u56 Z3279 56),Z7584,(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3591,Z7849,(R u20 Z157 20)⟩,⟨(R u88 Z1124 88),Z5283,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u44 Z1832 44),Z6442,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u49 Z2586 49),Z7205,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z460,Z3856,Z460,Z460⟩,⟨Z1345,Z5797,Z1345,Z1345⟩,⟨(R u39 Z1999 39),Z6674,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7383,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z563,(R (R Z4811 u8 8) u72 72),Z563,Z563⟩,⟨(R (R Z1465 u84 84) u124 124),Z6080,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R Z2238 u108 108),Z6805,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3051,Z7490,Z3051,Z3051⟩⟩,⟨⟨Z778,Z4973,Z778,Z778⟩,⟨(R u93 Z1593 93),Z6276,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2385 45),Z6992,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3320,Z7625,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3376,Z7725,Z35⟩,⟨(R (R Z933 u81 81) u84 84),Z5045,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R Z1733 u33 33),(R Z6330 u80 80),(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨Z2469,(R Z7074 u80 80),Z2469,Z2469⟩⟩,⟨⟨(R u65 Z239 65),Z3649,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1177 88),(R (R Z5500 u60 60) u124 124),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R Z1869 u108 108),Z6534,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z7278,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z500,(R (R Z4734 u8 8) u72 72),Z500,Z500⟩,⟨Z1382,Z5954,Z1382,Z1382⟩,⟨(R u45 Z2089 45),Z6742,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u113 Z2921 113),(R Z7412 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u44 Z584 44),(R (R Z4840 u8 8) u72 72),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u93 Z1496 93),Z6140,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2297 45),Z6840,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3206,Z7527,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3458,Z7764,(R u65 Z68 65)⟩,⟨(R u20 Z993 20),Z5136,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1762 u97 97),Z6369,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2512 113),Z7119,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3730,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R Z5650 u60 60) u124 124),(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,⟨Z1948,Z6580,Z1948,Z1948⟩,⟨Z2742,(R Z7305 u80 80),Z2742,Z2742⟩⟩,⟨⟨Z524,(R (R Z4755 u8 8) u72 72),Z524,Z524⟩,⟨Z1405,Z5996,Z1405,Z1405⟩,⟨Z2171,Z6770,Z2171,Z2171⟩,⟨Z2991,(R Z7445 u80 80),Z2991,Z2991⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4869 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1528 93),Z6196,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2324 109),Z6870,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3259,Z7554,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3531,Z7807,(R u65 Z115 65)⟩,⟨(R u93 Z1083 93),Z5213,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z1820 44),Z6414,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2553 113),Z7165,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3823,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1323,(R (R Z5744 u60 60) u124 124),Z1323,Z1323⟩,⟨Z1972,Z6624,Z1972,Z1972⟩,⟨Z2785,Z7349,Z2785,Z2785⟩⟩,⟨⟨Z548,(R (R Z4774 u8 8) u72 72),Z548,Z548⟩,⟨Z1425,Z6036,Z1425,Z1425⟩,⟨(R u44 Z2199 44),(R Z6790 u80 80),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3037,(R Z7466 u80 80),Z3037,Z3037⟩⟩,⟨⟨Z729,(R (R Z4918 u60 60) u124 124),Z729,Z729⟩,⟨(R u29 Z1565 29),Z6244,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2357 109),Z6951,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3294,Z7589,Z3294,Z3294⟩⟩⟩,⟨⟨⟨Z182,Z3614,Z182,Z182⟩,⟨(R u88 Z1132 88),(R (R Z5304 u60 60) u124 124),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u44 Z1836 44),Z6494,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u49 Z2590 49),Z7210,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z476,Z3868,Z476,Z476⟩,⟨Z1350,Z5802,Z1350,Z1350⟩,⟨Z2030,Z6682,Z2030,Z2030⟩,⟨(R u56 Z2841 56),Z7390,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z567,(R (R Z4816 u8 8) u72 72),Z567,Z567⟩,⟨(R u29 Z1473 29),Z6090,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u44 Z2243 44),Z6810,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7495,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z784,Z4993,Z784,Z784⟩,⟨Z1606,Z6284,Z1606,Z1606⟩,⟨(R u45 Z2395 45),Z7011,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3327,Z7691,Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3337,Z7700,(R u1 Z5 1)⟩,⟨Z796,Z5014,Z796,Z796⟩,⟨(R Z1631 u24 24),(R Z6294 u80 80),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u109 Z2411 109),Z7026,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3620,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R u88 Z1137 88),Z5434,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1848,Z6504,Z1848,Z1848⟩,⟨(R u113 Z2605 113),Z7239,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z485,Z3877,Z485,Z485⟩,⟨Z1356,(R (R Z5840 u60 60) u124 124),Z1356,Z1356⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6694,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u56 Z2848 56),(R Z7398 u80 80),(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨Z573,(R (R Z4824 u8 8) u72 72),Z573,Z573⟩,⟨(R u93 Z1485 93),Z6106,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u44 Z2251 44),Z6817,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3179,Z7512,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3417,Z7736,(R u1 Z40 1)⟩,⟨(R u20 Z943 20),(R (R Z5070 u60 60) u124 124),(R u20 Z943 20),(R u20 Z943 20)⟩,⟨Z1749,(R Z6342 u80 80),Z1749,Z1749⟩,⟨(R Z2485 u80 80),Z7084,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z269 u8 8),Z3680,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u88 Z1182 88),Z5592,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u109 Z1906 109),Z6550,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2681,Z7288,Z2681,Z2681⟩⟩,⟨⟨Z505,(R (R Z4740 u8 8) u72 72),Z505,Z505⟩,⟨Z1391,Z5966,Z1391,Z1391⟩,⟨(R u109 Z2121 109),Z6753,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2939 113),(R Z7420 u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z605,(R (R Z4849 u8 8) u72 72),Z605,Z605⟩,⟨(R u29 Z1501 29),Z6156,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2313 109),Z6847,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3216,Z7536,Z3216,Z3216⟩⟩⟩,⟨⟨⟨Z88,Z3465,Z7782,Z88⟩,⟨(R u20 Z1004 20),Z5160,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1799,Z6380,Z1799,Z1799⟩,⟨(R u49 Z2524 49),Z7131,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u39 Z315 39),Z3739,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u93 Z1281 93),(R (R Z5677 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1956,Z6592,Z1956,Z1956⟩,⟨Z2768,Z7312,Z2768,Z2768⟩⟩,⟨⟨Z536,(R (R Z4761 u8 8) u72 72),Z536,Z536⟩,⟨Z1410,Z6010,Z1410,Z1410⟩,⟨(R Z2184 u108 108),Z6777,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z2996 u124 124),(R Z7452 u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z694,(R (R Z4875 u8 8) u72 72),Z694,Z694⟩,⟨(R u93 Z1533 93),Z6214,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2330 45),Z6876,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u56 Z3266 56),Z7562,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3543,Z7833,(R u65 Z126 65)⟩,⟨Z1114,(R (R Z5244 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1825,Z6428,Z1825,Z1825⟩,⟨(R u113 Z2558 113),(R Z7192 u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3842,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1333,(R (R Z5771 u60 60) u124 124),Z1333,Z1333⟩,⟨(R u39 Z1980 39),Z6660,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u56 (R u39 Z2797 39) 56),Z7360,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z556,(R (R Z4782 u8 8) u72 72),Z556,Z556⟩,⟨Z1445,Z6052,Z1445,Z1445⟩,⟨Z2230,Z6796,Z2230,Z2230⟩,⟨Z3044,(R Z7478 u80 80),Z3044,Z3044⟩⟩,⟨⟨Z767,Z4935,Z767,Z767⟩,⟨(R u93 Z1580 93),Z6258,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2362 109),Z6965,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3313 u124 124),Z7606,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3352,Z7706,(R u65 Z19 65)⟩,⟨(R u20 Z894 20),(R (R Z5026 u60 60) u124 124),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u88 Z1641 88),(R Z6308 u80 80),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u109 Z2424 109),Z7054,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3637,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1148,(R (R Z5461 u60 60) u124 124),Z1148,Z1148⟩,⟨Z1856,Z6516,Z1856,Z1856⟩,⟨(R u113 Z2615 113),Z7248,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z491,Z3881,Z491,Z491⟩,⟨Z1360,(R (R Z5851 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2067,Z6708,Z2067,Z2067⟩,⟨(R u56 Z2857 56),(R Z7403 u80 80),(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨Z577,(R (R Z4829 u8 8) u72 72),Z577,Z577⟩,⟨(R u93 Z1489 93),Z6118,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u44 Z2260 44),Z6833,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3183,Z7517,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3427,Z7743,(R u1 Z45 1)⟩,⟨(R (R Z983 u81 81) u84 84),(R (R Z5112 u60 60) u124 124),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1753,Z6350,Z1753,Z1753⟩,⟨(R u49 Z2492 49),Z7089,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z282,Z3718,Z282,Z282⟩,⟨Z1187,Z5606,Z1187,Z1187⟩,⟨Z1936,Z6558,Z1936,Z1936⟩,⟨(R u113 Z2714 113),(R Z7296 u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z509,(R (R Z4746 u8 8) u72 72),Z509,Z509⟩,⟨Z1395,Z5978,Z1395,Z1395⟩,⟨Z2136,Z6762,Z2136,Z2136⟩,⟨(R Z2967 u60 60),(R Z7436 u80 80),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R Z615 u108 108),(R (R (R (R Z4856 u8 8) u60 60) u72 72) u124 124),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u29 Z1505 29),(R Z6174 u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2317 109),Z6854,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3237,Z7541,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3489,Z7786,(R u1 Z92 1)⟩,⟨(R u29 Z1044 29),(R (R Z5175 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6394,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u49 Z2530 49),Z7141,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z340,Z3759,Z340,Z340⟩,⟨(R u93 Z1293 93),(R (R Z5705 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1962,Z6606,Z1962,Z1962⟩,⟨Z2778,Z7321,Z2778,Z2778⟩⟩,⟨⟨Z541,(R (R Z4766 u8 8) u72 72),Z541,Z541⟩,⟨Z1414,Z6018,Z1414,Z1414⟩,⟨(R Z2188 u108 108),(R Z6782 u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3011,(R Z7457 u80 80),Z3011,Z3011⟩⟩,⟨⟨Z715,(R (R (R (R Z4891 u8 8) u60 60) u72 72) u124 124),Z715,Z715⟩,⟨Z1552,Z6222,Z1552,Z1552⟩,⟨(R u45 Z2334 45),Z6883,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u56 Z3273 56),Z7580,(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3572,Z7842,(R u65 Z130 65)⟩,⟨(R Z1119 u24 24),(R (R Z5274 u60 60) u124 124),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u44 Z1829 44),Z6436,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u49 Z2577 49),(R Z7197 u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3850,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1341,(R (R Z5780 u60 60) u124 124),Z1341,Z1341⟩,⟨(R u39 Z1993 39),Z6668,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2831,Z7369,Z2831,Z2831⟩⟩,⟨⟨Z560,(R (R Z4802 u8 8) u72 72),Z560,Z560⟩,⟨(R Z1462 u124 124),Z6068,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2235,Z6801,Z2235,Z2235⟩,⟨(R Z3048 u124 124),(R Z7486 u80 80),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4963 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1590 93),Z6270,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2382,Z6984,Z2382,Z2382⟩,⟨Z3317,Z7621,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3372,Z7719,(R u65 Z25 65)⟩,⟨(R (R Z930 u81 81) u84 84),Z5037,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R u88 Z1650 88),(R Z6318 u80 80),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u44 Z2453 44),Z7066,(R u44 Z2453 44),(R u44 Z2453 44)⟩⟩,⟨⟨(R u65 Z227 65),Z3644,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1172 u24 24),Z5474,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z1865 u108 108),Z6528,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2628,Z7260,Z2628,Z2628⟩⟩,⟨⟨Z497,Z3885,Z497,Z497⟩,⟨Z1374,(R (R Z5866 u60 60) u124 124),Z1374,Z1374⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6732,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2893,(R Z7408 u80 80),Z2893,Z2893⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4836 u8 8) u72 72),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u93 Z1493 93),Z6134,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R u44 Z2266 44) u60 60),Z6837,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3201,Z7522,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3454,Z7757,(R u65 Z65 65)⟩,⟨(R Z988 u81 81),Z5129,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1759 u97 97),Z6362,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2507 113),Z7098,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z292,Z3726,Z292,Z292⟩,⟨(R u88 Z1229 88),(R (R Z5635 u60 60) u124 124),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1945,Z6568,Z1945,Z1945⟩,⟨Z2731,(R Z7302 u80 80),Z2731,Z2731⟩⟩,⟨⟨Z518,(R (R Z4751 u8 8) u72 72),Z518,Z518⟩,⟨Z1402,Z5990,Z1402,Z1402⟩,⟨(R u44 Z2152 44),Z6766,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2982,(R Z7442 u80 80),Z2982,Z2982⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4863 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1509 29),Z6190,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2321 109),Z6861,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3254,Z7545,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3505,Z7803,(R u1 Z102 1)⟩,⟨(R u93 Z1076 93),(R (R Z5184 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6408,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u113 Z2550 113),Z7151,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3765,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1317,(R (R Z5735 u60 60) u124 124),Z1317,Z1317⟩,⟨Z1968,Z6614,Z1968,Z1968⟩,⟨(R Z2782 u120 120),Z7344,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z545,(R (R Z4771 u8 8) u72 72),Z545,Z545⟩,⟨Z1419,Z6026,Z1419,Z1419⟩,⟨(R u44 Z2196 44),(R Z6787 u80 80),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R Z3022 u60 60),(R Z7462 u80 80),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4903 u8 8) u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1556 29),(R Z6234 u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2338 45),(R Z6944 u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3280,Z7585,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3595,Z7851,(R u20 Z161 20)⟩,⟨(R u88 Z1125 88),Z5292,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u44 Z1833 44),Z6444,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u49 Z2587 49),Z7206,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z471,Z3857,Z471,Z471⟩,⟨Z1347,(R (R Z5799 u60 60) u124 124),Z1347,Z1347⟩,⟨(R u39 Z2000 39),Z6676,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R (R Z2837 u103 103) u120 120),Z7384,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z564,(R (R Z4812 u8 8) u72 72),Z564,Z564⟩,⟨(R u29 Z1468 29),Z6082,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2239 u108 108),Z6807,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7491,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z780,(R (R Z4976 u60 60) u124 124),Z780,Z780⟩,⟨(R u93 Z1594 93),Z6278,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2386 45),Z6995,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3323,Z7628,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3378,Z7728,(R u1 Z36 1)⟩,⟨(R Z934 u81 81),(R (R Z5048 u60 60) u124 124),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1734 u33 33),(R Z6332 u80 80),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨Z2475,(R Z7078 u80 80),Z2475,Z2475⟩⟩,⟨⟨Z244,Z3651,Z244,Z244⟩,⟨(R u88 Z1178 88),(R (R Z5506 u60 60) u124 124),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R Z1870 u108 108),Z6536,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2677 u84 84) u120 120),Z7280,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z501,(R (R Z4736 u8 8) u72 72),Z501,Z501⟩,⟨Z1383,Z5956,Z1383,Z1383⟩,⟨(R u45 Z2090 45),Z6743,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u113 Z2927 113),(R Z7413 u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4843 u8 8) u72 72),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u93 Z1497 93),Z6146,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2299 45),Z6842,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3207,Z7531,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3460,Z7770,(R u65 Z69 65)⟩,⟨(R u20 Z997 20),(R (R Z5145 u60 60) u124 124),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1763 u97 97),Z6370,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2515 113),Z7120,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3732,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120),(R (R Z5651 u60 60) u124 124),(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120)⟩,⟨Z1950,Z6582,Z1950,Z1950⟩,⟨(R u56 Z2748 56),(R Z7306 u80 80),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z531,(R (R Z4756 u8 8) u72 72),Z531,Z531⟩,⟨Z1406,Z5998,Z1406,Z1406⟩,⟨Z2179,Z6771,Z2179,Z2179⟩,⟨Z2992,(R Z7447 u80 80),Z2992,Z2992⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4870 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1529 93),Z6200,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2325 109),Z6871,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3260,Z7555,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3536,Z7809,(R u65 Z116 65)⟩,⟨(R u93 Z1088 93),(R (R Z5219 u60 60) u124 124),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1821,Z6416,Z1821,Z1821⟩,⟨(R u113 Z2554 113),(R Z7173 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z406,Z3826,Z406,Z406⟩,⟨Z1327,(R (R Z5750 u60 60) u124 124),Z1327,Z1327⟩,⟨Z1973,Z6628,Z1973,Z1973⟩,⟨(R Z2786 u120 120),Z7351,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z550,(R (R Z4775 u8 8) u72 72),Z550,Z550⟩,⟨(R u20 Z1427 20),Z6038,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2203,(R Z6791 u80 80),Z2203,Z2203⟩,⟨Z3038,(R Z7467 u80 80),Z3038,Z3038⟩⟩,⟨⟨Z746,Z4922,Z746,Z746⟩,⟨(R u29 Z1566 29),Z6250,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2358 109),Z6953,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3300,Z7591,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z3615,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R u88 Z1133 88),(R (R Z5310 u60 60) u124 124),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1837,Z6496,Z1837,Z1837⟩,⟨(R u49 Z2591 49),Z7211,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z478,Z3873,Z478,Z478⟩,⟨Z1352,(R (R Z5804 u60 60) u124 124),Z1352,Z1352⟩,⟨(R u39 Z2032 39),Z6684,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u56 Z2842 56),Z7393,(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z4817 u8 8) u72 72),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u29 Z1474 29),Z6094,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u44 Z2244 44),Z6812,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7496,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z787,(R (R Z4999 u60 60) u124 124),Z787,Z787⟩,⟨(R Z1627 u24 24),Z6286,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z7012,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3328,Z7692,Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3339,Z7701,(R u1 Z9 1)⟩,⟨(R Z799 u8 8),(R (R Z5018 u60 60) u124 124),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R Z1632 u24 24),(R Z6298 u80 80),(R Z1632 u24 24),(R Z1632 u24 24)⟩,⟨(R u109 Z2412 109),Z7029,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3632,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1138,(R (R Z5440 u60 60) u124 124),Z1138,Z1138⟩,⟨Z1850,Z6510,Z1850,Z1850⟩,⟨(R u113 Z2612 113),Z7242,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z486,Z3878,Z486,Z486⟩,⟨Z1357,Z5841,Z1357,Z1357⟩,⟨(R u56 Z2042 56),Z6696,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 Z2851 56),(R Z7400 u80 80),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4825 u8 8) u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u93 Z1486 93),Z6108,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u44 Z2253 44),Z6829,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3180,Z7513,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3420,Z7738,(R u1 Z42 1)⟩,⟨(R Z962 u17 17),Z5089,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1750,(R Z6344 u80 80),Z1750,Z1750⟩,⟨(R (R Z2486 u80 80) u108 108),Z7085,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R Z270 u8 8),Z3682,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u88 Z1183 88),Z5593,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u109 Z1917 109),Z6552,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2682 49),Z7292,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z506,(R (R Z4741 u8 8) u72 72),Z506,Z506⟩,⟨Z1392,(R Z5970 u80 80),Z1392,Z1392⟩,⟨(R u109 Z2122 109),Z6755,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2942,(R Z7421 u80 80),Z2942,Z2942⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4850 u8 8) u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1502 29),Z6158,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2314 109),Z6848,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3232,Z7537,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3467,Z7783,(R u1 Z89 1)⟩,⟨(R u20 Z1005 20),(R (R Z5162 u60 60) u124 124),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1800,Z6382,Z1800,Z1800⟩,⟨(R u49 Z2525 49),Z7133,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u39 Z318 39),Z3741,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R u93 Z1286 93),(R (R Z5690 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1957,Z6594,Z1957,Z1957⟩,⟨Z2769,Z7314,Z2769,Z2769⟩⟩,⟨⟨Z537,(R (R Z4762 u8 8) u72 72),Z537,Z537⟩,⟨Z1411,Z6012,Z1411,Z1411⟩,⟨(R Z2185 u108 108),Z6778,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2997,(R Z7453 u80 80),Z2997,Z2997⟩⟩,⟨⟨Z695,(R (R (R (R Z4886 u8 8) u60 60) u72 72) u124 124),Z695,Z695⟩,⟨(R u93 Z1534 93),Z6216,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2331 45),Z6877,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3267,Z7566,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3563,Z7835,(R u65 Z127 65)⟩,⟨(R Z1116 u24 24),Z5252,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u44 Z1826 44),Z6430,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2574,(R Z7193 u80 80),Z2574,Z2574⟩⟩,⟨⟨(R u65 Z441 65),Z3843,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1335,Z5772,Z1335,Z1335⟩,⟨(R u39 Z1983 39),Z6662,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u39 Z2804 39),Z7361,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z557,(R (R Z4783 u8 8) u72 72),Z557,Z557⟩,⟨Z1451,Z6058,Z1451,Z1451⟩,⟨Z2231,Z6797,Z2231,Z2231⟩,⟨Z3045,(R Z7481 u80 80),Z3045,Z3045⟩⟩,⟨⟨Z768,Z4954,Z768,Z768⟩,⟨(R u93 Z1581 93),Z6260,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2363 109),Z6969,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3314 u120 120),Z7618,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3353,Z7707,(R u65 Z20 65)⟩,⟨(R Z908 u17 17),Z5027,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u88 Z1643 88),(R Z6310 u80 80),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2435,Z7057,Z2435,Z2435⟩⟩,⟨⟨(R u1 Z207 1),Z3639,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1167,Z5464,Z1167,Z1167⟩,⟨Z1857,Z6518,Z1857,Z1857⟩,⟨(R u113 Z2616 113),Z7251,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z492,Z3882,Z492,Z492⟩,⟨Z1368,Z5852,Z1368,Z1368⟩,⟨(R (R Z2077 u103 103) u120 120),Z6712,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u56 Z2861 56),(R Z7405 u80 80),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R u44 Z578 44),(R (R Z4831 u8 8) u72 72),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u93 Z1490 93),Z6126,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R u44 Z2263 44) u60 60),Z6834,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨Z3195,Z7518,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3430,Z7747,(R u65 Z62 65)⟩,⟨(R (R Z984 u81 81) u84 84),Z5114,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1755,Z6352,Z1755,Z1755⟩,⟨(R u49 Z2496 49),Z7091,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z283,Z3719,Z283,Z283⟩,⟨Z1190,Z5610,Z1190,Z1190⟩,⟨Z1937,Z6560,Z1937,Z1937⟩,⟨(R u113 Z2719 113),(R Z7298 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z510,(R (R (R (R Z4748 u8 8) u60 60) u72 72) u124 124),Z510,Z510⟩,⟨Z1396,Z5980,Z1396,Z1396⟩,⟨(R u44 Z2140 44),Z6763,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R Z2970 u60 60),(R Z7438 u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4858 u8 8) u72 72),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1506 29),Z6178,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2318 109),Z6855,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3242,Z7542,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3495,Z7789,(R u1 Z99 1)⟩,⟨(R u29 Z1056 29),Z5176,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6398,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u49 Z2531 49),Z7143,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z343,Z3762,Z343,Z343⟩,⟨(R Z1304 u81 81),(R (R Z5706 u60 60) u124 124),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z1963,Z6608,Z1963,Z1963⟩,⟨Z2779,Z7323,Z2779,Z2779⟩⟩,⟨⟨Z542,(R (R Z4767 u8 8) u72 72),Z542,Z542⟩,⟨(R u20 Z1415 20),Z6020,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2189,(R Z6783 u80 80),Z2189,Z2189⟩,⟨Z3018,(R Z7458 u80 80),Z3018,Z3018⟩⟩,⟨⟨(R Z718 u80 80),(R (R (R (R Z4895 u8 8) u60 60) u72 72) u124 124),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1553,Z6224,Z1553,Z1553⟩,⟨(R u45 Z2335 45),Z6887,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3274,Z7582,Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z139,Z3575,Z7844,Z139⟩,⟨(R Z1121 u24 24),Z5280,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1830,Z6438,Z1830,Z1830⟩,⟨(R u49 Z2578 49),(R Z7199 u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z455,Z3854,Z455,Z455⟩,⟨Z1343,(R (R Z5786 u60 60) u124 124),Z1343,Z1343⟩,⟨(R u39 Z1996 39),Z6670,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R Z2834 u103 103) u120 120),Z7375,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z561,(R (R Z4804 u8 8) u72 72),Z561,Z561⟩,⟨(R (R Z1463 u84 84) u124 124),Z6072,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R Z2236 u108 108),Z6803,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3049 u124 124),(R Z7487 u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z774 u80 80),Z4964,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1591 93),Z6272,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2383 45),Z6986,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3318,Z7622,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3373,Z7722,(R u65 Z28 65)⟩,⟨(R (R Z931 u81 81) u84 84),(R (R Z5039 u60 60) u124 124),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R Z1655 u80 80),(R Z6326 u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u44 Z2454 44),(R Z7068 u80 80),(R u44 Z2454 44),(R u44 Z2454 44)⟩⟩,⟨⟨(R u65 Z232 65),Z3645,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1173 u24 24),(R (R Z5478 u60 60) u124 124),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z1866 u108 108),Z6530,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u56 (R u20 Z2647 20) 56),Z7261,(R u56 (R u20 Z2647 20) 56),(R u56 (R u20 Z2647 20) 56)⟩⟩,⟨⟨Z498,Z3886,Z498,Z498⟩,⟨Z1377,(R (R Z5867 u60 60) u124 124),Z1377,Z1377⟩,⟨Z2083,Z6734,Z2083,Z2083⟩,⟨(R u49 Z2895 49),(R Z7409 u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z582,(R (R Z4837 u8 8) u72 72),Z582,Z582⟩,⟨(R u93 Z1494 93),Z6136,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R u44 Z2267 44) u60 60),Z6838,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨Z3202,Z7523,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3455,Z7758,(R u65 Z66 65)⟩,⟨(R u20 Z991 20),Z5131,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1760 u97 97),Z6366,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2508 113),Z7101,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z293,Z3727,Z293,Z293⟩,⟨(R (R u88 (R Z1249 u84 84) 88) u120 120),Z5637,(R (R u88 (R Z1249 u84 84) 88) u120 120),(R (R u88 (R Z1249 u84 84) 88) u120 120)⟩,⟨Z1946,Z6572,Z1946,Z1946⟩,⟨Z2734,(R Z7303 u80 80),Z2734,Z2734⟩⟩,⟨⟨Z519,(R (R Z4753 u8 8) u72 72),Z519,Z519⟩,⟨Z1403,Z5992,Z1403,Z1403⟩,⟨Z2156,Z6768,Z2156,Z2156⟩,⟨Z2989,(R Z7443 u80 80),Z2989,Z2989⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R (R Z4865 u8 8) u60 60) u72 72) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1510 29),Z6192,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2322 109),Z6862,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3255,Z7552,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3528,Z7804,(R u1 Z103 1)⟩,⟨(R u93 Z1077 93),(R (R Z5190 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1818,Z6410,Z1818,Z1818⟩,⟨(R u113 Z2551 113),Z7158,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3767,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1321,(R (R Z5740 u60 60) u124 124),Z1321,Z1321⟩,⟨Z1969,Z6616,Z1969,Z1969⟩,⟨(R Z2783 u120 120),Z7345,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z546,(R (R Z4772 u8 8) u72 72),Z546,Z546⟩,⟨(R u20 Z1421 20),Z6028,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u44 Z2197 44),(R Z6788 u80 80),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z3023 u60 60),(R Z7463 u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z722,Z4912,Z722,Z722⟩,⟨(R u29 Z1557 29),Z6238,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2339 45),Z6949,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u56 Z3284 56),Z7587,(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3596,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1127,(R (R Z5295 u60 60) u124 124),Z1127,Z1127⟩,⟨Z1834,Z6446,Z1834,Z1834⟩,⟨(R u49 Z2588 49),Z7207,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z472,Z3861,Z472,Z472⟩,⟨Z1348,Z5800,Z1348,Z1348⟩,⟨(R u39 Z2001 39),Z6678,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R (R Z2838 u103 103) u120 120),Z7386,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z565,(R (R Z4813 u8 8) u72 72),Z565,Z565⟩,⟨(R u29 Z1469 29),Z6084,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2240 u108 108),Z6808,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7492,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z781,Z4978,Z781,Z781⟩,⟨(R u93 Z1595 93),Z6280,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7003,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3325,Z7688,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3382,Z7732,(R u1 Z37 1)⟩,⟨Z936,(R (R Z5054 u60 60) u124 124),Z936,Z936⟩,⟨(R Z1735 u33 33),(R Z6334 u80 80),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R Z2482 u108 108),(R Z7080 u80 80),(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z247,Z3672,Z247,Z247⟩,⟨(R u88 Z1179 88),(R (R Z5507 u60 60) u124 124),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1871,Z6540,Z1871,Z1871⟩,⟨(R (R Z2678 u84 84) u124 124),Z7281,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z502,(R (R Z4737 u8 8) u72 72),Z502,Z502⟩,⟨Z1388,Z5958,Z1388,Z1388⟩,⟨(R u109 Z2110 109),Z6744,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2928 113),(R Z7414 u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z593,(R (R (R (R Z4846 u8 8) u60 60) u72 72) u124 124),Z593,Z593⟩,⟨(R u93 Z1498 93),Z6148,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2303 45),Z6843,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3208,Z7533,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3462,Z7772,(R u65 Z70 65)⟩,⟨(R u20 Z998 20),Z5146,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1765,Z6371,Z1765,Z1765⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7122,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3733,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120),(R (R Z5660 u60 60) u124 124),(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120)⟩,⟨Z1951,Z6584,Z1951,Z1951⟩,⟨(R u56 Z2749 56),Z7307,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z533,(R (R Z4757 u8 8) u72 72),Z533,Z533⟩,⟨Z1407,Z6000,Z1407,Z1407⟩,⟨Z2180,Z6773,Z2180,Z2180⟩,⟨(R Z2993 u124 124),(R Z7448 u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z682,(R (R Z4871 u8 8) u72 72),Z682,Z682⟩,⟨(R u93 Z1530 93),Z6204,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2326 109),Z6872,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3261,Z7556,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3538,Z7810,(R u65 Z117 65)⟩,⟨(R Z1091 u81 81),Z5220,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1822,Z6418,Z1822,Z1822⟩,⟨(R u113 Z2555 113),Z7177,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3827,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1328,(R (R Z5751 u60 60) u124 124),Z1328,Z1328⟩,⟨Z1974,Z6654,Z1974,Z1974⟩,⟨Z2787,Z7352,Z2787,Z2787⟩⟩,⟨⟨Z551,(R (R Z4777 u8 8) u72 72),Z551,Z551⟩,⟨(R u20 Z1430 20),(R Z6042 u80 80),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2209,(R Z6792 u80 80),Z2209,Z2209⟩,⟨Z3041,(R Z7475 u80 80),Z3041,Z3041⟩⟩,⟨⟨Z747,Z4928,Z747,Z747⟩,⟨(R u29 Z1567 29),Z6252,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2359 109),Z6955,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3306,Z7592,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3617,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u88 Z1134 88),(R (R Z5311 u60 60) u124 124),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u44 Z1838 44),Z6498,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2602 113),Z7218,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z481,Z3874,Z481,Z481⟩,⟨Z1353,(R (R Z5808 u60 60) u124 124),Z1353,Z1353⟩,⟨(R u56 (R u39 Z2033 39) 56),Z6688,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u56 Z2843 56),Z7395,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z570,(R (R Z4819 u8 8) u72 72),Z570,Z570⟩,⟨(R u29 Z1477 29),Z6096,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u44 Z2246 44),Z6813,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7497,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z789,Z5000,Z789,Z789⟩,⟨(R Z1628 u24 24),Z6288,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z7015,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3331,Z7694,Z3331,Z3331⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37786 ok37786)
